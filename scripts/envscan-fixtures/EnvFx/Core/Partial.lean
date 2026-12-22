/-! Envscan fixture: a `partial` definition. -/
partial def EnvFx.collatz (n : Nat) : Nat :=
  if n ≤ 1 then 0 else if n % 2 = 0 then EnvFx.collatz (n / 2) + 1 else EnvFx.collatz (3 * n + 1) + 1
