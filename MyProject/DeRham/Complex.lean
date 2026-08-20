import Mathlib.Algebra.Category.ModuleCat.Basic
import MyProject.DeRham.Basic
import MyProject.DeRham.ExteriorDeriv
import MyProject.DeRham.Jet

noncomputable section

open CategoryTheory
open exteriorPower

namespace DeRham

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The de Rham differential on 0-forms. -/
noncomputable abbrev dZero (s : S) : Omega R S 1 :=
  exteriorDerivZero R S s

theorem d_zero_apply (s : S) :
    dZero R S s = ιMulti S 1 fun _ => KaehlerDifferential.DLinearMap R S s :=
  exteriorDerivZero_apply R S s

theorem dZero_algebraMap (r : R) : dZero R S (algebraMap R S r) = 0 :=
  exteriorDerivZero_algebraMap R S r

/-- Exterior derivative on `Ω^n_{S/R}` as an `R`-linear map.

* `n = 0`: universal Kähler derivation `S → Ω¹`.
* `n ≥ 1`: jet construction `exteriorDerivSuccJetLM` (true `R`-linear `d`). -/
noncomputable def deRhamDeriv (n : ℕ) : Omega R S n →ₗ[R] Omega R S (n + 1) := by
  match n with
  | 0 => exact exteriorDerivZeroLM R S
  | n + 1 => exact exteriorDerivSuccJetLM R S n

theorem deRhamDeriv_zero : deRhamDeriv R S 0 = exteriorDerivZeroLM R S := rfl

theorem deRhamDeriv_algebraMap (r : R) :
    deRhamDeriv R S 0 (algebraMap R S r) = 0 := by
  rw [deRhamDeriv_zero, exteriorDerivZeroLM_apply, exteriorDerivZero_algebraMap]

theorem deRhamDeriv_succ (n : ℕ) :
    deRhamDeriv R S (n + 1) = exteriorDerivSuccJetLM R S n := rfl

theorem deRhamDeriv_one : deRhamDeriv R S 1 = exteriorDerivOneLM R S := by
  rw [deRhamDeriv_succ, exteriorDerivSuccJetLM_zero]

/-- On monomials, `d` agrees with the classical Leibniz formula. -/
theorem deRhamDeriv_monomial (n : ℕ) (s : S) (g : Fin (n + 1) → S) :
    deRhamDeriv R S (n + 1) (monomialForm R S (n + 1) s g) =
      exteriorDerivMonomial R S (n + 1) s g := by
  match n with
  | 0 =>
    rw [deRhamDeriv_one]
    exact exteriorDerivOneLM_monomialForm R S s g
  | m + 1 =>
    rw [deRhamDeriv_succ]
    exact exteriorDerivSuccJetLM_monomial R S (m + 1) s g

/-- `d² = 0` in all degrees. -/
theorem deRhamDeriv_comp_succ (n : ℕ) :
    (deRhamDeriv R S (n + 1)).comp (deRhamDeriv R S n) = 0 := by
  match n with
  | 0 =>
    ext ω
    dsimp
    rw [deRhamDeriv_zero, deRhamDeriv_one, exteriorDerivZeroLM_apply,
      exteriorDerivOneLM_exteriorDerivZero]
    rfl
  | m + 1 =>
    rw [deRhamDeriv_succ, deRhamDeriv_succ]
    exact exteriorDerivSuccJetLM_comp_succ R S m

/-- Bundle `Ω^n_{S/R}` as an object of `ModuleCat R`. -/
noncomputable def omegaModuleCat (n : ℕ) : ModuleCat R := by
  letI : AddCommGroup (Omega R S n) := Omega.addCommGroup' R S n
  letI : Module R (Omega R S n) := Omega.moduleR' R S n
  exact ModuleCat.of R (Omega R S n)

/-- The algebraic de Rham cochain complex `(Ω^•_{S/R}, d)`. -/
noncomputable def deRhamComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n => omegaModuleCat R S n)
    (fun n => ModuleCat.ofHom (deRhamDeriv R S n)) (fun n => by
      apply ModuleCat.hom_ext
      simp [ModuleCat.hom_comp]
      exact deRhamDeriv_comp_succ R S n)

end DeRham
