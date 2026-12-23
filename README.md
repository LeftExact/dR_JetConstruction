# The algebraic de Rham complex in Lean 4, via jet modules

[![Lean Action CI](https://github.com/LeftExact/dR_JetConstruction/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/LeftExact/dR_JetConstruction/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization, built on Mathlib, of the algebraic de Rham complex of a commutative algebra.
For commutative rings `R → S` it constructs an `R`-linear exterior derivative on the exterior powers of the Kähler differentials, proves `d² = 0`, and packages the result as a cochain complex of `R`-modules.
No smoothness or finiteness is assumed.

> This is a small experiment with the jet technique, later used in [dRW_LZ](https://github.com/LeftExact/dRW_LZ). For a more concise construction of the same complex, see [Riou's construction](https://github.com/leanprover-community/mathlib4/pull/18551), compared [below](#comparison-with-rious-construction).
>
> I do **NOT** recommend forking this repository.

## Main result

### Mathematical setting

Let `R` be a commutative ring and `S` a commutative `R`-algebra. Write `Ω[S⁄R]` for the module of Kähler differentials and

```
Ω⁰ = S,    Ωⁿ = ⋀[S]^n Ω[S⁄R]  for n ≥ 1.
```

In Lean this is `DeRham.Omega R S n`. Each `Ωⁿ` is an `S`-module, and an `R`-module by restriction along `R → S`.
The main result is the existence of `R`-linear maps `d : Ωⁿ → Ωⁿ⁺¹` in all degrees such that

* in degree 0, `d` is the universal derivation `S → Ω¹`;
* `d(s · dg₀ ∧ ⋯ ∧ dgₙ) = ds ∧ dg₀ ∧ ⋯ ∧ dgₙ`;
* `d ∘ d = 0`.

### The statement

```lean
import MyProject.DeRham.Complex

open DeRham

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

-- the exterior derivative, in every degree
noncomputable example (n : ℕ) : Omega R S n →ₗ[R] Omega R S (n + 1) := deRhamDeriv R S n

-- its value on `s · dg₀ ∧ ⋯ ∧ dgₙ`
example (n : ℕ) (s : S) (g : Fin (n + 1) → S) :
    deRhamDeriv R S (n + 1) (monomialForm R S (n + 1) s g) =
      exteriorDerivMonomial R S (n + 1) s g :=
  deRhamDeriv_monomial R S n s g

-- `d² = 0`
example (n : ℕ) : (deRhamDeriv R S (n + 1)).comp (deRhamDeriv R S n) = 0 :=
  deRhamDeriv_comp_succ R S n
```

The main declarations, all in the namespace `DeRham`, are

| Content | Lean |
| --- | --- |
| The modules `Ωⁿ` | `Omega` |
| The forms `s · dg₀ ∧ ⋯ ∧ dgₙ` and `ds ∧ dg₀ ∧ ⋯ ∧ dgₙ` | `monomialForm`, `exteriorDerivMonomial` |
| The map `d : Ωⁿ → Ωⁿ⁺¹` | `deRhamDeriv` |
| `d` in degree 0 is the universal derivation | `deRhamDeriv_zero`, `d_zero_apply` |
| `d` vanishes on the image of `R` in `S` | `deRhamDeriv_algebraMap` |
| The formula for `d` on monomials | `deRhamDeriv_monomial` |
| `d ∘ d = 0` | `deRhamDeriv_comp_succ` |
| The complex `(Ω^•, d)` as a `CochainComplex (ModuleCat R) ℕ` | `deRhamComplex` |

## The construction

The map `d` is `R`-linear but not `S`-linear, since `d(sω) = ds ∧ ω + s dω`.
So the universal property of exterior powers over `S` does not produce it directly.
The jet module repairs this by building the extra term `ds ∧ ω` into the module structure.

**Step 1: the jet module.** For `p ≥ 0` let `E_p = Ω^{p+1} × Ω^{p+2}` with the twisted `S`-action

```
s • (α, β) = (s • α, s • β + ds ∧ α).
```

This is an `S`-module, by the Leibniz rule for `d : S → Ω¹`.

**Step 2: 1-forms.** The map `s ↦ (ds, 0)` is an `R`-derivation `S → E_0`.
For the Leibniz rule one needs `ds ∧ dt + dt ∧ ds = 0`, which holds in `Ω²`.
The universal property of `Ω[S⁄R]` gives an `S`-linear map `Ω¹ → E_0` with `s dt ↦ (s dt, ds ∧ dt)`.

**Step 3: higher forms.** The map

```
E_0^{n+1} → E_n,    (αᵢ, βᵢ)ᵢ ↦ (α₀ ∧ ⋯ ∧ αₙ, Σᵢ (-1)ⁱ βᵢ ∧ α₀ ∧ ⋯ α̂ᵢ ⋯ ∧ αₙ)
```

is `S`-multilinear and alternating for the twisted actions, so it induces an `S`-linear map `⋀^{n+1} E_0 → E_n`.

**Step 4: the derivative.** `d` is the composite

```
Ω^{n+1} ⟶ ⋀^{n+1} E_0 ⟶ E_n ⟶ Ω^{n+2},
```

where the last map is the second projection. That projection is only `R`-linear, and this is why `d` is only `R`-linear.

**Step 5: `d² = 0`.** The monomials `s · dg₀ ∧ ⋯ ∧ dgₙ` span `Ω^{n+1}` over `R`, and `d²` vanishes on them because `d1 = 0`.

| Step | Lean |
| --- | --- |
| 1 | `Jet` and its `Module S` instance |
| 2 | `jetDeriv`, `jetOfKaehler`, `jetOfOneForm_monomial` |
| 3 | `jetWedgeOnVectors`, `jetWedgeAlternating`, `jetWedgeLM` |
| 4 | `jetDerLM`, `exteriorDerivSuccJetLM`, `exteriorDerivSuccJetLM_monomial` |
| 5 | `span_monomialForm_eq_top`, `exteriorDerivSuccJetLM_comp_succ` |

## Repository layout

| Path | Content |
| --- | --- |
| `MyProject/DeRham/Basic.lean` | The modules `Omega R S n` with their `R`- and `S`-module structures |
| `MyProject/DeRham/ExteriorDeriv.lean` | `d` in degree 0, monomial forms, wedging with a 1-form |
| `MyProject/DeRham/Jet.lean` | The jet modules and `d` in positive degrees |
| `MyProject/DeRham/Complex.lean` | `d` in all degrees, `d² = 0`, and the complex |
| `Main.lean` | Executable; imports `Complex.lean` |

## Not formalized

* The wedge product on `Ω^•` as a graded algebra, and the graded Leibniz rule for products of forms.
* Functoriality in `R → S`.
* Uniqueness of `d`, and the universal property of `Ω^•` as a differential graded algebra.

## Comparison with Riou's construction

Joël Riou's Mathlib pull request [#18551](https://github.com/leanprover-community/mathlib4/pull/18551) (opened on 2 November 2024, closed on 24 October 2026 without being merged) constructs the same complex in the same generality: any commutative ring `R` and commutative `R`-algebra `S`, with no further hypothesis.
In both, `d` is determined by `d(s · dg₁ ∧ ⋯ ∧ dgₙ) = ds ∧ dg₁ ∧ ⋯ ∧ dgₙ`, `d² = 0` is proved, and the result is a `CochainComplex (ModuleCat R) ℕ`.
The difficulty is also the same: `d` is not `S`-linear, so one has to show that this formula is well defined.

| | This repository | Riou |
| --- | --- | --- |
| Why `d` is well defined | `d` is a composite of maps that already exist: an `S`-linear map into the jet module, followed by an `R`-linear projection | `⋀[S]^n Ω[S⁄R]` is presented as an `R`-module by generators `(s, g₁, …, gₙ)` and relations, and the formula is checked on each relation |
| Where the Leibniz rule enters | in the twisted `S`-action on the jet module | in the relation for products `g = b₁b₂` |
| Main work | the jet module is an `S`-module, and the wedge of jets is `S`-multilinear and alternating | the presentation of the exterior power over `S`, and its restriction to `R` |
| Formula on monomials | a theorem | holds by construction |
| `d² = 0` | checked on monomials, after proving that they span | checked on the generators of the presentation |
| Degree 0 | `Ω⁰ = S` by definition | `Ω⁰ = ⋀[S]^0 Ω[S⁄R]` |
| Length | about 1,350 lines, using only Mathlib | 432 lines for the complex; the pull request adds 2,836 lines in all, mostly general results on presentations, tensor products and exterior powers |

Riou's approach gives more along the way, namely an explicit presentation of `⋀[S]^n Ω[S⁄R]` as an `R`-module, and its supporting results are of independent use.
The jet approach needs no presentation, and it carries over to other modules of differentials with a universal property, such as the divided power differentials in [dRW_LZ](https://github.com/LeftExact/dRW_LZ).
Neither one treats the product on `Ω^•` or functoriality.

## Similar work

This project was set up with the Mathlib of 16 June 2026 and first pushed to GitHub on 20 August 2026. The dates below say when each file was first added to its public repository.

**At the time of my construction, the constructions in Tau Ceti and AxiomMath/Stacks listed below were not available, and Mathlib did not contain the algebraic de Rham complex.**
Riou's pull request, compared above, was already open but not merged.

- **Mathlib** has the [Kähler differentials](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Kaehler/Basic.lean) (8 July 2023) and the [exterior powers](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/LinearAlgebra/ExteriorPower/Basic.lean) (4 December 2024) used here. As of 23 December 2026, it does not contain the algebraic de Rham complex.
- **Tau Ceti**, [`Kaehler/DeRham/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/RingTheory/Kaehler/DeRham/Basic.lean) (21 November 2026), constructs `d` on the whole exterior algebra of `Ω[S⁄R]`. It proves the graded Leibniz rule, uniqueness of `d`, the universal property as a differential graded algebra, and functoriality. It is the better choice for further work.
- **AxiomMath/Stacks**, [`RingTheory/DeRham/Complex.lean`](https://github.com/AxiomMath/Stacks/blob/main/StacksFrontier/RingTheory/DeRham/Complex.lean) (4 November 2026), follows the Stacks Project, [Tag 0FKF](https://stacks.math.columbia.edu/tag/0FKF). It gives the same complex as a `CochainComplex` of modules and proves that the rule for `d` on monomials determines it.
- **[dRW_LZ](https://github.com/LeftExact/dRW_LZ)** (13 December 2026) uses the jet technique of this repository for the divided power de Rham complex, and adds the product and functoriality.

## Building

Requires [elan](https://github.com/leanprover/elan). The configuration pins

* Lean `leanprover/lean4:v4.31.0` (`lean-toolchain`);
* Mathlib [`3eb2cbf91c0e2ce5fddf184f5d5b0457a210585e`](https://github.com/leanprover-community/mathlib4/commit/3eb2cbf91c0e2ce5fddf184f5d5b0457a210585e), of 16 June 2026 (`lakefile.toml` and `lake-manifest.json`).

From the repository root:

```bash
lake exe cache get   # download prebuilt Mathlib
lake build           # builds the library MyProject and the executable my_project
lake exe my_project  # prints a success message
```

The code does not compile against the Mathlib of 27 August 2026 or of 18 December 2026.

## Development

The mathematical design of the formalization is by Fei Ren.
The Lean code was written with the AI coding tool Freebuff (formerly Codebuff), using the models available to it at the time, under the author's direction, and checked by the Lean compiler.

## How to cite

```bibtex
@software{Ren_dR_JetConstruction,
  author = {Fei Ren},
  title  = {The algebraic de {Rham} complex in {Lean} 4, via jet modules},
  year   = {2026},
  url    = {https://github.com/LeftExact/dR_JetConstruction}
}
```

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
