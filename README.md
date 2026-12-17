# SpiralWave

This project proves that spectral stability (in an appropriate sense) implies nonlinear
stability for spiral waves on $\mathbb{R}^2$. Nonlinear stability is understood in the
Lyapunov sense, against $C_{\mathrm{ub}}$-perturbations.

Additionally, it proves that for small nonzero twist, the complex Ginzburg-Landau (CGL)
spiral satisfies the spectral assumptions and is therefore nonlinearly stable.

The theorem statements (without proof) are fully contained in
[Challenge.lean](Challenge.lean). These include:
- A definition of spiral waves (`IsSmoothSpiral`).
- A formulation of spectral stability (`IsStableOutgoingWaveTrain`, `IsStableCore`).
- The nonlinear stability theorem (`relative_equilibrium_uniformly_stable`).
- Spectral stability of the CGL spiral (`cgl_spiral_satisfies_hypotheses`).

The definitions of the CGL spiral profile (`cgl_U`) and wavenumber (`cgl_K`) are left
as `sorry` and are constructed as part of the proof. The theorems
`cgl_spiral_continuation` and `cgl_wavenumber_continuation` identify the profile
and wavenumber as a continuation from the degree-one vortex.

Proofs of the statements above (including construction of `cgl_U` and `cgl_K`) are
contained in [Solution.lean](Solution.lean) and its imports.

## Verification

To audit the theorem statements, examine [Challenge.lean](Challenge.lean) (which imports only Mathlib).

To verify the proof, first run `lake exe cache get` (optional, to fetch the Mathlib cache) and then
```
lake comparator
```
which should output
```
Your solution is okay!
```
The comparator verifies that the theorem statements specified in `comparator.json`
match those in `Challenge.lean`, that their proofs are accepted by the Lean kernel,
and that they use only the permitted axioms.

The project is pinned to Lean and Mathlib version `4.37.0`.

## AI usage

The theorem statements in `Challenge.lean` were written mostly by hand. Proofs were 
autonomously developed and formalized by GPT-6 Astra using Codex in VSCode.

## Funding

This work was supported by:
- The NWO VICI subsidy VI.C.242.087.
- A grant of access to OpenAI models through the ChatGPT for Academic Researchers program.

## License

This project is licensed under the [Apache License 2.0](LICENSE).