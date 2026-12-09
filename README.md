# Spectral Consistency and the Spectral Turan Problem for the Regular Icosahedron (Lean 4)

Standalone Palomar-ready Lean 4 (`module`-system) formalization.

- **Companion paper & verification record:** [NousResearch/math-and-science (`spectral_turan_icosahedron`)](https://github.com/NousResearch/math-and-science/tree/4b8b4f146622a6a6f1438a64589c05ccb72d5380/spectral_turan_icosahedron)
- **Target specification:** [`Challenge.lean`](Challenge.lean)
- **Verified proof entrypoint:** [`Solution.lean`](Solution.lean)
- **Comparator config:** [`comparator.json`](comparator.json)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

## Verified theorems

- `SpectralTuranIcosahedron.icosahedron_spectral_turan`

All theorems use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Reproducing locally

```bash
lake exe cache get
lake build
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --paranoid
```

## License

MIT — see [LICENSE](LICENSE).
