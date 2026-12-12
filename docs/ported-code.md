# Ported code

lean-gtk reuses proved code from safe-pdf (MIT, same organisation) instead of re-deriving it
(Plan.md §6.3 item 9): geometry, flattening, fill, stroke, inflate, TrueType and similar
modules. A port keeps its proofs. Every ported file is recorded here, in the same commit that
adds it.

Rules:

* Copy the file together with its proofs and adapt only names, imports and numeric types
  (safe-pdf's decimal `Fixed` at the content stage becomes `Len`/`Rat`; its 1/256-pixel `Int`
  device stage is kept). Do not weaken a theorem to make a port fit: record the obstacle in
  the ledger instead.
* Ported files obey lean-gtk's integrity rules (`CLAUDE.md`), not safe-pdf's. A construct the
  rules forbid (`Float`, `!` accessors, `native_decide`, ...) must be removed in the port,
  with the proof repaired.
* The baseline is safe-pdf commit `c5e694d63eff613103037b9c273ecb072ad8a8ba` (branch
  `phase-14-signature-verification`), per the ledger's Decisions of 2026-12-12. A task that
  ports from a later commit records that commit in its row.
* Keep the upstream MIT notice where the file carries one.
* One row per lean-gtk file. If a file combines several sources, give one row per source.

| lean-gtk file | source repo | source commit | source file | notes |
|---|---|---|---|---|
