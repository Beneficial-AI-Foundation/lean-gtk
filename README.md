# lean-gtk

A GUI toolkit written in Lean 4: the GTK stack rebuilt (not bound), a declarative API, and
machine-checked safety properties. Early development; see [Plan.md](Plan.md) for the design
and [progress.md](progress.md) for where the work stands.

## Building

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in
`lean-toolchain` (Lean 4.36.0). There are no Lake dependencies.

```
lake build
lake build tests && lake exe tests
```

The commands, guards and conventions are listed in [CLAUDE.md](CLAUDE.md).

## Licence

MIT — see [LICENSE](LICENSE).
