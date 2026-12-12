import EnvFx.Core.Leak
/-! Capscan fixture: a test executable (root named `Tests*`) may reach IO anywhere. -/
def main : IO Unit := EnvFx.leak
