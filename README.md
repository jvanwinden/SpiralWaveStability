# SpiralWave

This project proves that spectral stability implies nonlinear
stability for spiral waves on $$\mathbb{R}^2$$. Additionally, it proves
that the small-twist complex Ginzburg-Landau spiral satisfies the spectral
assumptions, and is therefore nonlinearly stable.

To audit the theorem statement, examine `Challenge.lean` (which imports only Mathlib).
The main results are:
- `SpiralWave.relative_equilibrium_uniformly_stable`: spectral stability implies nonlinear (Lyapunov) stability against $$C_{\mathrm{ub}}$$-perturbations.
- `SpiralWave.cgl_spiral_satisfies_hypotheses`: the one-armed spiral in the small-twist CGL equation satisfies the spectral stability hypotheses.


## Verification

To verify the proof, first run `lake exe cache get` (optional, to fetch the Mathlib cache) and then 
```
lake comparator
```
which should output 
```
Your solution is okay!
```

The project is pinned to Lean and Mathlib version `4.37.0`.
This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.

## License

This project is licensed under the [Apache License 2.0](LICENSE).
