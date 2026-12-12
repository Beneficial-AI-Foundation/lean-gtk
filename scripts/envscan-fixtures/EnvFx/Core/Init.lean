/-! Capscan fixture: an `initialize` reading the environment, never referenced by `main`. -/
initialize EnvFx.home : Option String ← IO.getEnv "HOME"
