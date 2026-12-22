import LeanGtk.Spec.Stability.PulseClient

/-!
# Proofs for the sound-server client (Plan.md §4.15 M-7 (a), (d), M-9)
-/

namespace LeanGtk.Proofs
open Pulse Pulse.Wire Pulse.Client

variable {lim : Limits} {κ : Type}

/-- The fields of `Client.State`. -/
theorem pulse_client_bounded : Spec.pulse_client_bounded :=
  fun _ _ s => ⟨s.wf.1, s.wf.2.1, s.wf.2.2, s.small⟩

/-- Restates `State.receive_append`. -/
theorem pulse_client_split_independent : Spec.pulse_client_split_independent := by
  intro lim κ s a b
  have h := s.receive_append a b
  dsimp only at h
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

private theorem find_entry {l : List (Entry κ)} (nd : (l.map (·.tag)).Nodup) {e : Entry κ}
    (he : e ∈ l) : l.find? (Entry.has e.tag) = some e ∧
      l.Perm (e :: l.eraseP (Entry.has e.tag)) := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem he
  have ha : ∀ a ∈ as, ¬ Entry.has e.tag a = true := by
    intro a h eq
    rw [List.map_append, List.nodup_append] at nd
    exact nd.2.2 a.tag (List.mem_map_of_mem h) e.tag (by simp) (eq_of_beq eq)
  have self : Entry.has e.tag e = true := beq_self_eq_true e.tag
  refine ⟨List.find?_eq_some_iff_append.mpr ⟨self, as, bs, rfl, fun a h => by simpa using ha a h⟩,
    ?_⟩
  rw [List.eraseP_append_right _ ha, List.eraseP_cons_of_pos self]
  exact List.perm_middle

private theorem handle_control {p : Phase κ} {payload : ByteArray} {m : ServerMessage}
    (hp : p.isFailed = false) (h : ServerMessage.decode lim payload = .ok m) :
    handle lim p (.control payload) = match m with
      | .reply tag => onReply lim p tag payload
      | .error tag code => onError p tag code
      | m => { phase := p, events := #[.notice m] } := by
  unfold handle ServerMessage.ofFrame
  simp only [hp, Bool.false_eq_true, ↓reduceIte, h, Except.map]
  cases m <;> rfl

/-- `State.receive_frame` and the cases of `onReply` and `onError`. -/
theorem pulse_client_reply_attributed : Spec.pulse_client_reply_attributed := by
  intro lim κ s input payload hr ok after events
  obtain ⟨h1, -, h3, -⟩ := s.receive_frame input (.control payload) ok
  have h1 : after = _ := h1
  have h3 : events = _ := h3
  have wf := s.wf
  generalize s.phase = p at hr h1 h3 wf ⊢
  cases p with
  | ready next pending =>
    refine ⟨fun e he hd => ?_, fun e he code hd => ?_, fun tag ht hd => ?_⟩
    · obtain ⟨hf, perm⟩ := find_entry wf.1 he
      rw [handle_control rfl hd] at h1 h3
      simp only [onReply, hf] at h1 h3
      constructor
      · intro body hb
        rw [hb] at h1 h3
        rw [h1, h3]
        exact ⟨rfl, rfl, perm⟩
      · intro error hb
        rw [hb] at h1 h3
        rw [h1, h3]
        exact ⟨rfl, rfl⟩
    · obtain ⟨hf, perm⟩ := find_entry wf.1 he
      rw [handle_control rfl hd] at h1 h3
      simp only [onError, hf] at h1 h3
      rw [h1, h3]
      exact ⟨rfl, rfl, perm⟩
    · have hf : pending.find? (Entry.has tag) = none :=
        List.find?_eq_none.mpr fun e he eq => ht e he (eq_of_beq eq)
      rcases hd with hd | ⟨code, hd⟩
      · rw [handle_control rfl hd] at h1 h3
        simp only [onReply, hf] at h1 h3
        exact ⟨_, h3, h1⟩
      · rw [handle_control rfl hd] at h1 h3
        simp only [onError, hf] at h1 h3
        exact ⟨_, h3, h1⟩
  | _ => cases hr

/-- By definition of `shapeOf`. -/
theorem pulse_client_reply_shapes : Spec.pulse_client_reply_shapes :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Restates `History.accounted`. -/
theorem pulse_client_answers_once : Spec.pulse_client_answers_once :=
  fun _ _ _ _ _ _ ok ops => History.accounted (History.accounted_start ok) ops

/-- Restates `State.request_iff` and `State.request_ok`. -/
theorem pulse_client_request : Spec.pulse_client_request := by
  intro lim κ s key r
  refine ⟨State.request_iff, fun sent ok => ?_⟩
  obtain ⟨hr, -, -, h1, h2, h3, h4, h5, h6, h7, h8⟩ := State.request_ok ok
  refine ⟨h1, h2, h3, fun e he eq => h4 ?_, h5, h6, h7, h8⟩
  cases hp : s.phase with
  | ready next pending =>
    rw [hp] at he
    rw [← eq]
    exact List.mem_map_of_mem he
  | _ => rw [hp] at hr; cases hr

/-- Restates `State.receive_outcome`. -/
theorem pulse_client_total : Spec.pulse_client_total := by
  intro lim κ s input h r
  rcases s.receive_outcome input h with ⟨h1, h2⟩ | ⟨reason, before, h1, h2, h3, h4⟩
  · exact .inl ⟨h1, fun reason m => by cases h2 _ m⟩
  · exact .inr ⟨reason, before, h1, h2, fun other m => (by cases h3 _ m), h4⟩

private theorem refused {s : State lim κ} (h : s.phase.isReady = false) :
    (∀ key r, ∃ e, s.request key r = .error e) ∧
      ∀ channel data, ∃ e, s.audio channel data = .error e := by
  constructor
  · intro key r
    cases hr : s.request key r with
    | error e => exact ⟨e, rfl⟩
    | ok sent =>
      have := (State.request_ok hr).1
      rw [h] at this
      cases this
  · intro channel data
    unfold State.audio
    split
    · rename_i hp
      rw [hp] at h
      cases h
    · exact ⟨_, rfl⟩

/-- `State.receive_failed`, and the definitions of the other operations. -/
theorem pulse_client_failure_final : Spec.pulse_client_failure_final := by
  intro lim κ s
  constructor
  · intro h
    have hr : s.phase.isReady = false := by
      obtain ⟨reason, hp⟩ := Phase.isFailed_iff.mp h
      rw [hp]
      rfl
    exact ⟨fun input => s.receive_failed input h,
      by unfold State.disconnect; simp only [h, ↓reduceIte], refused hr⟩
  · intro h
    unfold State.disconnect
    simp only [h, Bool.false_eq_true, ↓reduceIte, and_self]

/-- `State.receive_frame` and the last cases of `handle`. -/
theorem pulse_client_notices : Spec.pulse_client_notices := by
  intro lim κ s input hp
  constructor
  · intro payload m ok hd nr ne
    obtain ⟨h1, -, h3, h4⟩ := s.receive_frame input (.control payload) ok
    rw [handle_control hp hd] at h1 h3 h4
    cases m with
    | reply t => exact absurd rfl (nr t)
    | error t c => exact absurd rfl (ne t c)
    | _ => exact ⟨h1, h3, h4⟩
  · intro channel data ok
    obtain ⟨h1, -, h3, h4⟩ := s.receive_frame input (.audio channel 0 .relative data) ok
    have e : handle lim s.phase (.audio channel 0 .relative data) = { phase := s.phase } := by
      unfold handle ServerMessage.ofFrame
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
    rw [e] at h1 h3 h4
    exact ⟨h1, h3, h4⟩

/-- `Request.encode_ok_iff` for the two packets, and `State.receive_send`. -/
theorem pulse_client_start : Spec.pulse_client_start := by
  refine ⟨fun lim κ name cookie => ⟨?_, fun s bytes ok => ?_⟩, fun _ _ _ h => refused h,
    fun _ _ s input => s.receive_send input⟩
  · have ha := Request.encode_ok_iff (lim := lim) (tag := authTag) (r := .auth cookie)
    have hn := Request.encode_ok_iff (lim := lim) (tag := nameTag) (r := .setClientName name)
    have t1 : authTag ≠ Request.reservedTag := by decide
    have t2 : nameTag ≠ Request.reservedTag := by decide
    constructor
    · rintro ⟨r, ok⟩
      unfold start at ok
      split at ok
      · rename_i h1 h2
        have a := ha.mp ⟨_, h1⟩
        have b := hn.mp ⟨_, h2⟩
        exact ⟨b.2.1, a.2.2, b.2.2⟩
      · cases ok
      · cases ok
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨a, ea⟩ := ha.mpr ⟨t1, trivial, h2⟩
      obtain ⟨b, eb⟩ := hn.mpr ⟨t2, h1, h3⟩
      unfold start
      rw [ea, eb]
      exact ⟨_, rfl⟩
  · unfold start at ok
    split at ok
    · rename_i h1 h2
      cases ok
      exact ⟨h1, rfl, _, h2, rfl⟩
    · cases ok
    · cases ok

/-- `State.receive_frame` and the handshake cases of `onReply` and `onError`. -/
theorem pulse_client_handshake : Spec.pulse_client_handshake := by
  constructor
  · intro lim κ s input payload ok r
    obtain ⟨h1, -, h3, h4⟩ := s.receive_frame input (.control payload) ok
    have h1 : r.state.phase = _ := h1
    have h3 : r.events = _ := h3
    have h4 : r.send = _ := h4
    refine ⟨fun z hello hp => ⟨fun v hd hb => ?_, fun code hd => ?_⟩,
      fun hp => ⟨fun i hd hb => ?_, fun code hd => ?_⟩⟩
    all_goals
      rw [hp, handle_control rfl hd] at h1 h3 h4
      simp only [onReply, onError, authTag, nameTag, ↓reduceIte] at h1 h3 h4
    · rw [hb] at h1 h3 h4
      exact ⟨h1, h3, h4⟩
    · exact ⟨h1, h4⟩
    · rw [hb] at h1 h3
      rw [h1]
      exact ⟨rfl, rfl, h3⟩
    · exact h1
  · intro reason
    cases reason <;> simp [Failure.reconnect, ServerError.accessDenied, and_comm]

private theorem given_some {v : Option String} {x : String} :
    Address.given v = some x ↔ v = some x ∧ x ≠ "" := by
  simp [Address.given, Option.filter_eq_some_iff]

private theorem given_none {v : Option String} :
    Address.given v = none ↔ v = none ∨ v = some "" := by
  cases v <;> simp [Address.given, Option.filter]

private theorem unix_cons (path : List Char) :
    String.ofList ('u' :: 'n' :: 'i' :: 'x' :: ':' :: path) = "unix:" ++ String.ofList path := by
  apply String.toList_injective
  simp

private theorem noList_iff {value : String} : value.toList.any Address.listChar = false ↔
    ∀ c ∈ value.toList, c.isWhitespace = false ∧ c ≠ '{' ∧ c ≠ '}' := by
  simp [Address.listChar, List.any_eq_false, and_assoc]

/-- `SocketPath.facts` and the cases of `explicitPath`. -/
theorem pulse_server_address : Spec.pulse_server_address := by
  intro env s h
  refine ⟨Address.SocketPath.facts s.valid, ?_⟩
  unfold Address.server at h
  split at h
  · rename_i value hv
    obtain ⟨hv, ne⟩ := given_some.mp hv
    refine .inl ⟨value, hv, ne, ?_⟩
    split at h
    · rename_i path hp
      have e := Address.Server.ofPath_ok h
      unfold Address.explicitPath at hp
      split at hp
      · cases hp
      · rename_i hl
        refine ⟨?_, noList_iff.mp (by simpa using hl)⟩
        split at hp
        · cases hp; exact .inl e.symm
        · rename_i l hs
          cases hp
          right
          rw [e, ← unix_cons, ← hs, String.ofList_toList]
        · cases hp
    · cases h
  · rename_i hv
    refine .inr ⟨given_none.mp hv, ?_⟩
    split at h
    · rename_i dir hd
      obtain ⟨hd, ne⟩ := given_some.mp hd
      exact ⟨dir, hd, ne, Address.Server.ofPath_ok h⟩
    · cases h

/-- The converse, by the same cases. -/
theorem pulse_server_address_accepted : Spec.pulse_server_address_accepted := by
  constructor
  · intro env dir h1 h2 ne hp
    refine ⟨⟨_, hp⟩, ?_, rfl⟩
    unfold Address.server
    rw [given_none.mpr (.inl h1), given_some.mpr ⟨h2, ne⟩]
    exact Address.Server.ofPath_valid hp
  · intro env path value h1 ne hv hl hp
    refine ⟨⟨_, hp⟩, ?_, rfl⟩
    have e : Address.explicitPath value = .ok path := by
      unfold Address.explicitPath
      rw [noList_iff.mpr hl]
      rcases hv with rfl | ⟨rfl, hs⟩
      · have : ("unix:" ++ path).toList = 'u' :: 'n' :: 'i' :: 'x' :: ':' :: path.toList := by simp
        rw [this]
        simp [String.ofList_toList]
      · cases hc : value.toList with
        | nil => rw [hc] at hs; cases hs
        | cons c cs =>
          rw [hc] at hs
          cases hs
          rfl
    unfold Address.server
    rw [given_some.mpr ⟨h1, ne⟩]
    dsimp only
    rw [e]
    exact Address.Server.ofPath_valid hp

/-- The four candidates, one variable at a time. -/
theorem pulse_cookie_paths : Spec.pulse_cookie_paths := by
  intro env
  constructor
  · refine List.filter_sublist.trans ?_
    unfold Address.cookieCandidates
    have g : ∀ v : Option String, Address.given v = none ∨ Address.given v = some (v.getD "") := by
      intro v
      cases v with
      | none => exact .inl rfl
      | some x => by_cases h : x = "" <;> simp [Address.given, Option.filter, h]
    rcases g env.pulseCookie with h1 | h1 <;> rcases g env.configHome with h2 | h2 <;>
      rcases g env.home with h3 | h3 <;> rw [h1, h2, h3] <;> simp
  · intro path
    have named (v : Option String) (t : String) : some path = (Address.given v).map (· ++ t) ↔
        ∃ dir, v = some dir ∧ dir ≠ "" ∧ path = dir ++ t := by
      rw [eq_comm, Option.map_eq_some_iff]
      exact exists_congr fun dir => by rw [given_some, and_assoc, eq_comm (b := path)]
    have ok : decide (Address.CookiePath path) = true ↔
        path.toList.head? = some '/' ∧ ∀ c ∈ path.toList, c ≠ '\x00' := by
      rw [decide_eq_true_iff]
      unfold Address.CookiePath
      simp
    unfold Address.cookiePaths Address.cookieCandidates
    rw [List.mem_filter, ok, and_comm]
    refine and_congr_right fun _ => ?_
    simp only [List.mem_filterMap, id, exists_eq_right, List.mem_cons, List.not_mem_nil, or_false,
      named]
    rw [eq_comm (a := some path), given_some]
    refine or_congr_right (or_congr_right ?_)
    constructor
    · rintro (⟨dir, h1, h2, h3⟩ | ⟨dir, h1, h2, h3⟩)
      · exact ⟨dir, h1, h2, .inl h3⟩
      · exact ⟨dir, h1, h2, .inr h3⟩
    · rintro ⟨dir, h1, h2, h3 | h3⟩
      · exact .inl ⟨dir, h1, h2, h3⟩
      · exact .inr ⟨dir, h1, h2, h3⟩

/-- Restates `Address.chooseCookie_eq`. -/
theorem pulse_cookie_choice : Spec.pulse_cookie_choice :=
  ⟨Address.chooseCookie_eq, by simp [Request.Cookie.zero]⟩

end LeanGtk.Proofs
