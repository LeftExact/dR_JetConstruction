import MyProject.DeRham.Basic

noncomputable section

open scoped TensorProduct Classical
open exteriorPower

namespace DeRham

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

section KaehlerDeriv

/-- `d` on a 0-form: the universal Kähler derivation, viewed as a 1-form in `⋀¹ Ω`. -/
noncomputable def exteriorDerivZero (s : S) : Omega R S 1 :=
  (exteriorPower.oneEquiv S (Ω[S⁄R])).symm (KaehlerDifferential.DLinearMap R S s)

/-- Relative constants: `d` kills the image of `algebraMap R → S`. -/
theorem exteriorDerivZero_algebraMap (r : R) :
    exteriorDerivZero R S (algebraMap R S r) = 0 := by
  have h : KaehlerDifferential.DLinearMap R S (algebraMap R S r) = 0 :=
    (KaehlerDifferential.D R S).map_algebraMap r
  simp [exteriorDerivZero, h]

/-- A wedge of exact 1-forms `D g₀ ∧ ⋯ ∧ D g_{n-1}`. -/
noncomputable def exactWedge (n : ℕ) (g : Fin n → S) : Omega R S n :=
  match n with
  | 0 => (1 : S)
  | n + 1 => ιMulti S (n + 1) fun i => KaehlerDifferential.DLinearMap R S (g i)

/-- Monomial form `f · (D g₀) ∧ ⋯ ∧ D g_{n-1}`. -/
noncomputable def monomialForm (n : ℕ) (f : S) (g : Fin n → S) : Omega R S n :=
  f • exactWedge R S n g

/-- Leibniz image of a monomial: `d(f · Dg₀ ∧ ⋯ ∧ Dg_{n-1}) = Df ∧ Dg₀ ∧ ⋯ ∧ Dg_{n-1}`. -/
noncomputable def exteriorDerivMonomial (n : ℕ) (f : S) (g : Fin n → S) : Omega R S (n + 1) :=
  exactWedge R S (n + 1) (Fin.cons f g)

/-- The exterior derivative on 0-forms as an `R`-linear map into `Ω¹`. -/
noncomputable def exteriorDerivZeroLM : S →ₗ[R] Omega R S 1 where
  toFun s := exteriorDerivZero R S s
  map_add' s t := by
    dsimp [exteriorDerivZero]
    rw [map_add (KaehlerDifferential.DLinearMap R S), map_add (oneEquiv S (Ω[S⁄R])).symm]
  map_smul' r s := by
    dsimp [exteriorDerivZero]
    rw [map_smul (KaehlerDifferential.DLinearMap R S)]
    rw [← IsScalarTower.algebraMap_smul (A := S) (M := Ω[S⁄R]) r (KaehlerDifferential.DLinearMap R S s)]
    rw [map_smul (oneEquiv S (Ω[S⁄R])).symm (algebraMap R S r)]
    rfl

@[simp]
theorem exteriorDerivZeroLM_apply (s : S) :
    exteriorDerivZeroLM R S s = exteriorDerivZero R S s := rfl

theorem exteriorDerivZero_apply (s : S) :
    exteriorDerivZero R S s = ιMulti S 1 fun _ => KaehlerDifferential.DLinearMap R S s := by
  dsimp [exteriorDerivZero]
  rw [← (oneEquiv S (Ω[S⁄R])).symm_apply_apply (ιMulti S 1 (fun _ => KaehlerDifferential.DLinearMap R S s)),
    oneEquiv_ιMulti]

@[simp]
theorem monomialForm_zero (f : S) (g : Fin 0 → S) : monomialForm R S 0 f g = f := by
  simp only [monomialForm, exactWedge]
  exact mul_one f

/-- Alternating map `v ↦ a ∧ v` into `⋀^{n + 2}`. -/
noncomputable def wedgeLeftVectorAlternating (n : ℕ) (a : Ω[S⁄R]) :
    Ω[S⁄R] [⋀^Fin (n + 1)]→ₗ[S] ↥(⋀[S]^(n + 2) (Ω[S⁄R])) :=
  AlternatingMap.curryLeft (ιMulti S (n + 2)) a

/-- Left-wedge a Kähler 1-vector against an `(n + 1)`-form. -/
noncomputable def wedgeLeftVectorLM (n : ℕ) (a : Ω[S⁄R]) : Omega R S (n + 1) →ₗ[R] Omega R S (n + 2) :=
  let f :=
    alternatingMapLinearEquiv (R := S) (M := Ω[S⁄R]) (n := n + 1)
      (N := ↥(⋀[S]^(n + 2) (Ω[S⁄R]))) (wedgeLeftVectorAlternating R S n a)
  { toFun := f
    map_add' := f.map_add
    map_smul' r ω := by
      haveI := Omega.isScalarTower_succ R S n
      haveI := Omega.isScalarTower_succ R S (n + 1)
      simp only [RingHom.id_apply]
      rw [← algebraMap_smul (A := S) (M := Omega R S (n + 1)) r ω, map_smul f (algebraMap R S r) ω,
        algebraMap_smul (A := S) (M := Omega R S (n + 2)) r (f ω)] }

theorem wedgeLeftVectorLM_apply_ιMulti (n : ℕ) (a : Ω[S⁄R]) (v : Fin (n + 1) → Ω[S⁄R]) :
    wedgeLeftVectorLM R S n a (ιMulti S (n + 1) v) = ιMulti S (n + 2) (Fin.cons a v) := by
  dsimp [wedgeLeftVectorLM, wedgeLeftVectorAlternating]
  simp [alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.curryLeft_apply_apply,
    Matrix.vecCons]

theorem wedgeLeftVectorLM_exactWedge (n : ℕ) (a : Ω[S⁄R]) (g : Fin (n + 1) → S) :
    wedgeLeftVectorLM R S n a (exactWedge R S (n + 1) g) =
      ιMulti S (n + 2) (Fin.cons a fun i => KaehlerDifferential.DLinearMap R S (g i)) := by
  rw [exactWedge]
  exact wedgeLeftVectorLM_apply_ιMulti R S n a _

theorem wedgeLeftVectorLM_monomial (n : ℕ) (f : S) (g : Fin (n + 1) → S) :
    wedgeLeftVectorLM R S n (KaehlerDifferential.DLinearMap R S f) (exactWedge R S (n + 1) g) =
      exteriorDerivMonomial R S (n + 1) f g := by
  rw [wedgeLeftVectorLM_exactWedge, exteriorDerivMonomial, exactWedge]
  congr 1
  ext j
  cases j using Fin.cases <;> simp [Fin.cons_zero, Fin.cons_succ]

/-- `D s ∧ ω`. -/
noncomputable def derivScalarWedge (n : ℕ) (s : S) (ω : Omega R S (n + 1)) : Omega R S (n + 2) :=
  wedgeLeftVectorLM R S n (KaehlerDifferential.DLinearMap R S s) ω

@[simp]
theorem derivScalarWedge_apply (n : ℕ) (s : S) (ω : Omega R S (n + 1)) :
    derivScalarWedge R S n s ω =
      wedgeLeftVectorLM R S n (KaehlerDifferential.DLinearMap R S s) ω := rfl

theorem derivScalarWedge_exactWedge (n : ℕ) (s : S) (g : Fin (n + 1) → S) :
    derivScalarWedge R S n s (exactWedge R S (n + 1) g) =
      exteriorDerivMonomial R S (n + 1) s g := by
  rw [derivScalarWedge]
  exact wedgeLeftVectorLM_monomial R S n s g

theorem wedgeLeftVectorLM_zero (n : ℕ) (ω : Omega R S (n + 1)) :
    wedgeLeftVectorLM R S n (0 : Ω[S⁄R]) ω = 0 := by
  dsimp [wedgeLeftVectorLM, wedgeLeftVectorAlternating]
  simp [map_zero]

theorem wedgeLeftVectorLM_map_smul_s (n : ℕ) (a : Ω[S⁄R]) (f : S) (ω : Omega R S (n + 1)) :
    wedgeLeftVectorLM R S n a (f • ω) = f • wedgeLeftVectorLM R S n a ω := by
  dsimp [wedgeLeftVectorLM, wedgeLeftVectorAlternating]
  simp only [map_smul]

end KaehlerDeriv

end DeRham

/-!
The obsolete hybrid `exteriorDerivSucc` / `exteriorDerivSuccAltLM` / `exteriorDerivSuccLM`
path (S-linear alternating maps + monomial case-split) has been removed. It could not define
a true de Rham differential (`d` is not S-linear; the Alt branch was identically zero). The
correct construction is the jet exterior derivative in `MyProject.DeRham.Jet`, wired into
`MyProject.DeRham.Complex`.
-/
