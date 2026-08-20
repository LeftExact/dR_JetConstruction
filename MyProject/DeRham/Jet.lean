import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import MyProject.DeRham.ExteriorDeriv

/-!
# Jet modules and the well-defined exterior derivative (construction skeleton)

The de Rham differential `d : Ω^{p+1} → Ω^{p+2}` is `R`-linear but not `S`-linear, so it
cannot be obtained from `S`-multilinear alternating maps directly. The classical fix:

* Equip `E_p := Ω^{p+1} × Ω^{p+2}` with the twisted `S`-action
  `s • (α, β) = (s • α, s • β + ds ∧ α)` (a square-zero extension encoding Leibniz).
* Then `s ↦ (ds, 0)` is an `R`-derivation `S → E₀` — the Leibniz defect in the second
  component cancels by antisymmetry of the wedge.
* The universal property of Kähler differentials yields an `S`-LINEAR map
  `jetOfKaehler : Ω¹ →ₗ[S] E₀` with `jetOfKaehler (s dt) = (s dt, ds ∧ dt)`:
  the twisted action produces the exterior derivative of monomials automatically.
* An `S`-alternating map `E₀^{n+1} → E_n` given by
  `(αᵢ, βᵢ)ᵢ ↦ (α₁∧⋯∧α_{n+1}, Σᵢ (-1)^i βᵢ∧α₁∧⋯α̂ᵢ⋯)` then gives, after composing with
  `⋀^{n+1} jetOfOneForm` and the (R-linear!) second projection, a genuine `R`-linear
  `d : Ω^{n+1} → Ω^{n+2}` (`exteriorDerivSuccJetLM`) with the correct Leibniz values on monomials.
-/

noncomputable section

open scoped TensorProduct
open exteriorPower

namespace DeRham

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-! ## Scalar rules for `DLinearMap`, the wedge, and `derivScalarWedge` -/

theorem DLinearMap_one : KaehlerDifferential.DLinearMap R S 1 = 0 :=
  (KaehlerDifferential.D R S).map_one_eq_zero

theorem DLinearMap_algebraMap (r : R) :
    KaehlerDifferential.DLinearMap R S (algebraMap R S r) = 0 :=
  (KaehlerDifferential.D R S).map_algebraMap r

theorem DLinearMap_leibniz (s t : S) :
    KaehlerDifferential.DLinearMap R S (s * t) =
      s • KaehlerDifferential.DLinearMap R S t + t • KaehlerDifferential.DLinearMap R S s :=
  (KaehlerDifferential.D R S).leibniz s t

theorem wedgeLeftVectorLM_add_vector (n : ℕ) (a b : Ω[S⁄R]) (ω : Omega R S (n + 1)) :
    wedgeLeftVectorLM R S n (a + b) ω =
      wedgeLeftVectorLM R S n a ω + wedgeLeftVectorLM R S n b ω := by
  dsimp [wedgeLeftVectorLM, wedgeLeftVectorAlternating]
  rw [map_add, map_add]
  rfl

theorem wedgeLeftVectorLM_smul_vector (n : ℕ) (t : S) (a : Ω[S⁄R]) (ω : Omega R S (n + 1)) :
    wedgeLeftVectorLM R S n (t • a) ω = t • wedgeLeftVectorLM R S n a ω := by
  dsimp [wedgeLeftVectorLM, wedgeLeftVectorAlternating]
  rw [map_smul, map_smul]
  rfl

theorem derivScalarWedge_zero_form (n : ℕ) (s : S) :
    derivScalarWedge R S n s (0 : Omega R S (n + 1)) = 0 := by
  dsimp [derivScalarWedge]
  exact map_zero _

theorem derivScalarWedge_add_form (n : ℕ) (s : S) (ω₁ ω₂ : Omega R S (n + 1)) :
    derivScalarWedge R S n s (ω₁ + ω₂) =
      derivScalarWedge R S n s ω₁ + derivScalarWedge R S n s ω₂ := by
  dsimp [derivScalarWedge]
  exact map_add _ ω₁ ω₂

theorem derivScalarWedge_smul_form (n : ℕ) (s t : S) (ω : Omega R S (n + 1)) :
    derivScalarWedge R S n s (t • ω) = t • derivScalarWedge R S n s ω := by
  dsimp [derivScalarWedge]
  exact wedgeLeftVectorLM_map_smul_s R S n _ t ω

theorem derivScalarWedge_zero_scalar (n : ℕ) (ω : Omega R S (n + 1)) :
    derivScalarWedge R S n (0 : S) ω = 0 := by
  dsimp [derivScalarWedge]
  rw [map_zero (KaehlerDifferential.DLinearMap R S), wedgeLeftVectorLM_zero]

theorem derivScalarWedge_one_scalar (n : ℕ) (ω : Omega R S (n + 1)) :
    derivScalarWedge R S n (1 : S) ω = 0 := by
  dsimp [derivScalarWedge]
  rw [DLinearMap_one, wedgeLeftVectorLM_zero]

theorem derivScalarWedge_add_scalar (n : ℕ) (s t : S) (ω : Omega R S (n + 1)) :
    derivScalarWedge R S n (s + t) ω =
      derivScalarWedge R S n s ω + derivScalarWedge R S n t ω := by
  dsimp [derivScalarWedge]
  rw [map_add (KaehlerDifferential.DLinearMap R S), wedgeLeftVectorLM_add_vector]

theorem derivScalarWedge_mul_scalar (n : ℕ) (s t : S) (ω : Omega R S (n + 1)) :
    derivScalarWedge R S n (s * t) ω =
      s • derivScalarWedge R S n t ω + t • derivScalarWedge R S n s ω := by
  dsimp [derivScalarWedge]
  rw [DLinearMap_leibniz, wedgeLeftVectorLM_add_vector, wedgeLeftVectorLM_smul_vector,
    wedgeLeftVectorLM_smul_vector]

theorem derivScalarWedge_algebraMap (n : ℕ) (r : R) (ω : Omega R S (n + 1)) :
    derivScalarWedge R S n (algebraMap R S r) ω = 0 := by
  dsimp [derivScalarWedge]
  rw [DLinearMap_algebraMap, wedgeLeftVectorLM_zero]

/-! ## Scalar rules for `exteriorDerivZero` -/

theorem exteriorDerivZero_add (s t : S) :
    exteriorDerivZero R S (s + t) = exteriorDerivZero R S s + exteriorDerivZero R S t := by
  dsimp [exteriorDerivZero]
  rw [map_add (KaehlerDifferential.DLinearMap R S), map_add]

theorem exteriorDerivZero_leibniz (s t : S) :
    exteriorDerivZero R S (s * t) =
      s • exteriorDerivZero R S t + t • exteriorDerivZero R S s := by
  dsimp [exteriorDerivZero]
  rw [DLinearMap_leibniz, map_add, map_smul, map_smul]

theorem exteriorDerivZero_one : exteriorDerivZero R S 1 = 0 := by
  dsimp [exteriorDerivZero]
  rw [DLinearMap_one, map_zero]

/-- `a ∧ b + b ∧ a = 0` in `⋀²`. -/
private theorem wedge_antisymm (a b : Ω[S⁄R]) :
    ιMulti S 2 (Fin.cons a fun _ => b) + ιMulti S 2 (Fin.cons b fun _ => a) = 0 := by
  have hswap :
      (Fin.cons a (fun _ => b) : Fin 2 → Ω[S⁄R]) ∘ Equiv.swap (0 : Fin 2) 1 =
        Fin.cons b fun _ => a := by
    funext k
    fin_cases k <;>
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.cons_zero]
  have h := AlternatingMap.map_swap (ιMulti S 2) (Fin.cons a fun _ => b)
    (i := 0) (j := 1) (by decide)
  rw [hswap] at h
  rw [h, add_neg_cancel]

/-! ## The jet module `E_p = Ω^{p+1} × Ω^{p+2}` with the twisted `S`-action -/

/-- Jet module: pairs `(α, β) : Ω^{p+1} × Ω^{p+2}` with `S`-action
`s • (α, β) = (s • α, s • β + ds ∧ α)`, encoding the Leibniz rule. -/
@[ext]
structure Jet (p : ℕ) where
  val : Omega R S (p + 1)
  der : Omega R S (p + 2)

namespace Jet

variable {p : ℕ}

noncomputable instance : Zero (Jet R S p) := ⟨⟨0, 0⟩⟩
noncomputable instance : Add (Jet R S p) := ⟨fun x y => ⟨x.val + y.val, x.der + y.der⟩⟩
noncomputable instance : Neg (Jet R S p) := ⟨fun x => ⟨-x.val, -x.der⟩⟩
noncomputable instance : Sub (Jet R S p) := ⟨fun x y => ⟨x.val - y.val, x.der - y.der⟩⟩
noncomputable instance : SMul ℕ (Jet R S p) := ⟨fun n x => ⟨n • x.val, n • x.der⟩⟩
noncomputable instance : SMul ℤ (Jet R S p) := ⟨fun n x => ⟨n • x.val, n • x.der⟩⟩

@[simp] theorem zero_val : (0 : Jet R S p).val = 0 := rfl
@[simp] theorem zero_der : (0 : Jet R S p).der = 0 := rfl
@[simp] theorem add_val (x y : Jet R S p) : (x + y).val = x.val + y.val := rfl
@[simp] theorem add_der (x y : Jet R S p) : (x + y).der = x.der + y.der := rfl
@[simp] theorem neg_val (x : Jet R S p) : (-x).val = -x.val := rfl
@[simp] theorem neg_der (x : Jet R S p) : (-x).der = -x.der := rfl
@[simp] theorem mk_val (α : Omega R S (p + 1)) (β : Omega R S (p + 2)) :
    (Jet.mk α β : Jet R S p).val = α := rfl
@[simp] theorem mk_der (α : Omega R S (p + 1)) (β : Omega R S (p + 2)) :
    (Jet.mk α β : Jet R S p).der = β := rfl

private def toProd (x : Jet R S p) : Omega R S (p + 1) × Omega R S (p + 2) := (x.val, x.der)

private theorem toProd_injective : Function.Injective (toProd R S (p := p)) := by
  intro x y h
  have h1 : x.val = y.val := congrArg Prod.fst h
  have h2 : x.der = y.der := congrArg Prod.snd h
  cases x
  cases y
  cases h1
  cases h2
  rfl

noncomputable instance : AddCommGroup (Jet R S p) :=
  (toProd_injective R S).addCommGroup (toProd R S)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Twisted `S`-action: `s • (α, β) = (s • α, s • β + ds ∧ α)`. -/
noncomputable instance : SMul S (Jet R S p) :=
  ⟨fun s x => ⟨s • x.val, s • x.der + derivScalarWedge R S p s x.val⟩⟩

@[simp] theorem smul_val (s : S) (x : Jet R S p) : (s • x).val = s • x.val := rfl
@[simp] theorem smul_der (s : S) (x : Jet R S p) :
    (s • x).der = s • x.der + derivScalarWedge R S p s x.val := rfl

noncomputable instance : Module S (Jet R S p) where
  one_smul x := by
    refine Jet.ext ?_ ?_
    · show (1 : S) • x.val = x.val
      exact one_smul S x.val
    · show (1 : S) • x.der + derivScalarWedge R S p 1 x.val = x.der
      rw [derivScalarWedge_one_scalar, one_smul, add_zero]
  mul_smul s t x := by
    refine Jet.ext ?_ ?_
    · show (s * t) • x.val = s • t • x.val
      exact mul_smul s t x.val
    · show (s * t) • x.der + derivScalarWedge R S p (s * t) x.val =
        s • (t • x.der + derivScalarWedge R S p t x.val) +
          derivScalarWedge R S p s (t • x.val)
      rw [derivScalarWedge_mul_scalar, derivScalarWedge_smul_form, mul_smul, smul_add]
      abel
  smul_zero s := by
    refine Jet.ext ?_ ?_
    · show s • (0 : Omega R S (p + 1)) = 0
      exact smul_zero s
    · show s • (0 : Omega R S (p + 2)) + derivScalarWedge R S p s (0 : Omega R S (p + 1)) = 0
      rw [derivScalarWedge_zero_form, smul_zero, add_zero]
  smul_add s x y := by
    refine Jet.ext ?_ ?_
    · show s • (x.val + y.val) = s • x.val + s • y.val
      exact smul_add s x.val y.val
    · show s • (x.der + y.der) + derivScalarWedge R S p s (x.val + y.val) =
        (s • x.der + derivScalarWedge R S p s x.val) +
          (s • y.der + derivScalarWedge R S p s y.val)
      rw [derivScalarWedge_add_form, smul_add]
      abel
  add_smul s t x := by
    refine Jet.ext ?_ ?_
    · show (s + t) • x.val = s • x.val + t • x.val
      exact add_smul s t x.val
    · show (s + t) • x.der + derivScalarWedge R S p (s + t) x.val =
        (s • x.der + derivScalarWedge R S p s x.val) +
          (t • x.der + derivScalarWedge R S p t x.val)
      rw [derivScalarWedge_add_scalar, add_smul]
      abel
  zero_smul x := by
    refine Jet.ext ?_ ?_
    · show (0 : S) • x.val = 0
      exact zero_smul S x.val
    · show (0 : S) • x.der + derivScalarWedge R S p 0 x.val = 0
      rw [derivScalarWedge_zero_scalar, zero_smul, add_zero]

noncomputable instance : Module R (Jet R S p) :=
  Module.compHom (Jet R S p) (algebraMap R S)

noncomputable instance : IsScalarTower R S (Jet R S p) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

@[simp] theorem rsmul_val (r : R) (x : Jet R S p) :
    ((r • x : Jet R S p)).val = algebraMap R S r • x.val := rfl

@[simp] theorem rsmul_der (r : R) (x : Jet R S p) :
    ((r • x : Jet R S p)).der =
      algebraMap R S r • x.der + derivScalarWedge R S p (algebraMap R S r) x.val := rfl

end Jet

/-! ## The universal derivation into `Jet 0` and the `S`-linear jet lift of 1-forms -/

/-- `s ↦ (ds, 0)` is an `R`-derivation into the twisted module `Jet 0`:
the Leibniz defect in the second component is `ds∧dt + dt∧ds = 0`. -/
noncomputable def jetDeriv : Derivation R S (Jet R S 0) where
  toFun s := ⟨exteriorDerivZero R S s, 0⟩
  map_add' s t := by
    refine Jet.ext ?_ ?_
    · simp only [Jet.add_val, exteriorDerivZero_add]
    · simp only [Jet.add_der, add_zero]
  map_smul' r s := by
    simp only [RingHom.id_apply]
    refine Jet.ext ?_ ?_
    · simp only [Jet.rsmul_val]
      rw [IsScalarTower.algebraMap_smul]
      exact map_smul (exteriorDerivZeroLM R S) r s
    · simp only [Jet.rsmul_der, smul_zero, zero_add, derivScalarWedge_algebraMap]
  map_one_eq_zero' := by
    refine Jet.ext ?_ ?_
    · show exteriorDerivZero R S 1 = 0
      exact exteriorDerivZero_one R S
    · rfl
  leibniz' s t := by
    refine Jet.ext ?_ ?_
    · show exteriorDerivZero R S (s * t) =
        s • exteriorDerivZero R S t + t • exteriorDerivZero R S s
      exact exteriorDerivZero_leibniz R S s t
    · show (0 : Omega R S 2) =
        (s • (0 : Omega R S 2) + derivScalarWedge R S 0 s (exteriorDerivZero R S t)) +
          (t • (0 : Omega R S 2) + derivScalarWedge R S 0 t (exteriorDerivZero R S s))
      rw [smul_zero, smul_zero, zero_add, zero_add, derivScalarWedge_apply,
        derivScalarWedge_apply, exteriorDerivZero_apply, exteriorDerivZero_apply,
        wedgeLeftVectorLM_apply_ιMulti, wedgeLeftVectorLM_apply_ιMulti]
      exact (wedge_antisymm R S _ _).symm

/-- The `S`-linear jet lift `Ω¹ →ₗ[S] Jet 0`, from the universal property of `Ω[S⁄R]`. -/
noncomputable def jetOfKaehler : Ω[S⁄R] →ₗ[S] Jet R S 0 :=
  (jetDeriv R S).liftKaehlerDifferential

@[simp]
theorem jetOfKaehler_D (t : S) :
    jetOfKaehler R S (KaehlerDifferential.D R S t) = ⟨exteriorDerivZero R S t, 0⟩ :=
  Derivation.liftKaehlerDifferential_comp_D (jetDeriv R S) t

/-- The jet lift of a 1-form in `⋀¹`. -/
noncomputable def jetOfOneForm : Omega R S 1 →ₗ[S] Jet R S 0 :=
  (jetOfKaehler R S).comp (oneEquiv S (Ω[S⁄R])).toLinearMap

theorem jetOfOneForm_exteriorDerivZero (t : S) :
    jetOfOneForm R S (exteriorDerivZero R S t) = ⟨exteriorDerivZero R S t, 0⟩ := by
  have h : oneEquiv S (Ω[S⁄R]) (exteriorDerivZero R S t) =
      KaehlerDifferential.DLinearMap R S t := by
    rw [exteriorDerivZero]
    exact (oneEquiv S (Ω[S⁄R])).apply_symm_apply _
  rw [jetOfOneForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
  exact jetOfKaehler_D R S t

/-- KEY LEIBNIZ VALUE: the jet of the monomial 1-form `s • dt` records the exterior
derivative `ds ∧ dt` in its second component — produced automatically by `S`-linearity
of `jetOfOneForm` and the twisted action. -/
theorem jetOfOneForm_monomial (s t : S) :
    jetOfOneForm R S (s • exteriorDerivZero R S t) =
      ⟨s • exteriorDerivZero R S t,
        derivScalarWedge R S 0 s (exteriorDerivZero R S t)⟩ := by
  rw [map_smul, jetOfOneForm_exteriorDerivZero]
  refine Jet.ext ?_ ?_
  · simp only [Jet.smul_val]
  · simp only [Jet.smul_der, smul_zero, zero_add]

/-! ## The true exterior derivative `d : Ω¹ → Ω²` via the jet projection -/

/-- Second-component projection `Jet p → Ω^{p+2}`, as an `R`-linear map.

Not `S`-linear: the twisted action contributes an extra `ds ∧ α` term. It is `R`-linear
because `d(algebraMap R S r) = 0`. -/
noncomputable def jetDerLM (p : ℕ) : Jet R S p →ₗ[R] Omega R S (p + 2) where
  toFun x := x.der
  map_add' _ _ := rfl
  map_smul' r x := by
    change (r • x).der = r • x.der
    rw [Jet.rsmul_der, derivScalarWedge_algebraMap, add_zero]
    exact (IsScalarTower.algebraMap_smul (A := S) (M := Omega R S (p + 2)) r x.der).symm

@[simp]
theorem jetDerLM_apply (p : ℕ) (x : Jet R S p) : jetDerLM R S p x = x.der := rfl

/-- The true exterior derivative on 1-forms: `d = jetDer ∘ jetOfOneForm`.

This is `R`-linear by construction, and on monomials `s • dt` it returns `ds ∧ dt`. -/
noncomputable def exteriorDerivOneLM : Omega R S 1 →ₗ[R] Omega R S 2 :=
  (jetDerLM R S 0).comp (LinearMap.restrictScalars R (jetOfOneForm R S))

@[simp]
theorem exteriorDerivOneLM_apply (ω : Omega R S 1) :
    exteriorDerivOneLM R S ω = (jetOfOneForm R S ω).der := rfl

/-- On the monomial 1-form `s • dt`, `d` is the Leibniz value `ds ∧ dt`. -/
theorem exteriorDerivOneLM_monomial (s t : S) :
    exteriorDerivOneLM R S (s • exteriorDerivZero R S t) =
      derivScalarWedge R S 0 s (exteriorDerivZero R S t) := by
  rw [exteriorDerivOneLM_apply, jetOfOneForm_monomial]

theorem exteriorDerivOneLM_exteriorDerivZero (t : S) :
    exteriorDerivOneLM R S (exteriorDerivZero R S t) = 0 := by
  have h := exteriorDerivOneLM_monomial R S 1 t
  rw [one_smul] at h
  rw [h, derivScalarWedge_one_scalar]

/-- Compatibility with the monomial API of `ExteriorDeriv.lean`. -/
theorem exteriorDerivOneLM_monomialForm (s : S) (g : Fin 1 → S) :
    exteriorDerivOneLM R S (monomialForm R S 1 s g) =
      exteriorDerivMonomial R S 1 s g := by
  have hg : g = fun _ => g 0 := funext fun i => by fin_cases i; rfl
  rw [hg]
  -- `monomialForm 1 s (const (g 0)) = s • exteriorDerivZero (g 0)`
  have hmono :
      monomialForm R S 1 s (fun _ => g 0) = s • exteriorDerivZero R S (g 0) := by
    simp [monomialForm, exactWedge, exteriorDerivZero_apply]
  rw [hmono, exteriorDerivOneLM_monomial]
  have hexact :
      exteriorDerivZero R S (g 0) = exactWedge R S 1 (fun _ => g 0) := by
    simp [exactWedge, exteriorDerivZero_apply]
  rw [hexact, derivScalarWedge_exactWedge]

/-! ## Jet wedge: `(Jet 0)^{n+1} → Jet n` and the true `d` in degree `≥ 1` -/

/-- Left-wedge a 2-form against an `n`-form via the exterior algebra product. -/
noncomputable def wedgeLeftTwoForm : ∀ (n : ℕ), Omega R S 2 → Omega R S n → Omega R S (n + 2)
  | 0, β, s => (Nat.zero_add 2).symm ▸ (s • β)
  | n + 1, β, ω =>
    let raw := (β : ExteriorAlgebra S (Ω[S⁄R])) * (ω : ExteriorAlgebra S (Ω[S⁄R]))
    have hmem : raw ∈ ⋀[S]^(2 + (n + 1)) (Ω[S⁄R]) :=
      SetLike.mul_mem_graded (A := fun i : ℕ => ⋀[S]^i (Ω[S⁄R])) β.property ω.property
    ⟨raw, (Nat.add_comm 2 (n + 1)) ▸ hmem⟩

theorem wedgeLeftTwoForm_zero (β : Omega R S 2) (s : S) :
    wedgeLeftTwoForm R S 0 β s = s • β := rfl

theorem wedgeLeftTwoForm_add_left (n : ℕ) (β₁ β₂ : Omega R S 2) (ω : Omega R S n) :
    wedgeLeftTwoForm R S n (β₁ + β₂) ω =
      wedgeLeftTwoForm R S n β₁ ω + wedgeLeftTwoForm R S n β₂ ω := by
  match n with
  | 0 =>
    simp [wedgeLeftTwoForm_zero, smul_add]
  | n + 1 =>
    apply Subtype.ext
    change (↑β₁ + ↑β₂) * (ω : ExteriorAlgebra S (Ω[S⁄R])) =
      (β₁ : ExteriorAlgebra S (Ω[S⁄R])) * ω + (β₂ : ExteriorAlgebra S (Ω[S⁄R])) * ω
    exact add_mul _ _ _

theorem wedgeLeftTwoForm_add_right (n : ℕ) (β : Omega R S 2) (ω₁ ω₂ : Omega R S n) :
    wedgeLeftTwoForm R S n β (ω₁ + ω₂) =
      wedgeLeftTwoForm R S n β ω₁ + wedgeLeftTwoForm R S n β ω₂ := by
  match n with
  | 0 =>
    simp [wedgeLeftTwoForm_zero, add_smul]
  | n + 1 =>
    apply Subtype.ext
    change (β : ExteriorAlgebra S (Ω[S⁄R])) * (↑ω₁ + ↑ω₂) =
      (β : ExteriorAlgebra S (Ω[S⁄R])) * ω₁ + (β : ExteriorAlgebra S (Ω[S⁄R])) * ω₂
    exact mul_add _ _ _

theorem wedgeLeftTwoForm_smul_left (n : ℕ) (t : S) (β : Omega R S 2) (ω : Omega R S n) :
    wedgeLeftTwoForm R S n (t • β) ω = t • wedgeLeftTwoForm R S n β ω := by
  match n with
  | 0 =>
    simpa [wedgeLeftTwoForm_zero] using (smul_comm t (ω : S) β).symm
  | n + 1 =>
    apply Subtype.ext
    change ((t • β : Omega R S 2) : ExteriorAlgebra S (Ω[S⁄R])) *
        (ω : ExteriorAlgebra S (Ω[S⁄R])) =
      t • ((β : ExteriorAlgebra S (Ω[S⁄R])) * ω)
    -- subtype coercion of `t • β` is `t • ↑β`
    change (t • (β : ExteriorAlgebra S (Ω[S⁄R]))) * ω = t • (↑β * ω)
    exact smul_mul_assoc t _ _

theorem wedgeLeftTwoForm_smul_right (n : ℕ) (t : S) (β : Omega R S 2) (ω : Omega R S n) :
    wedgeLeftTwoForm R S n β (t • ω) = t • wedgeLeftTwoForm R S n β ω := by
  match n with
  | 0 =>
    -- `Omega 0 = S`, so `t • ω` is ring multiplication
    simpa [wedgeLeftTwoForm_zero, smul_eq_mul] using mul_smul t (ω : S) β
  | n + 1 =>
    apply Subtype.ext
    change (β : ExteriorAlgebra S (Ω[S⁄R])) *
        ((t • ω : Omega R S (n + 1)) : ExteriorAlgebra S (Ω[S⁄R])) =
      t • ((β : ExteriorAlgebra S (Ω[S⁄R])) * ω)
    change ↑β * (t • (ω : ExteriorAlgebra S (Ω[S⁄R]))) = t • (↑β * ω)
    exact mul_smul_comm t _ _

theorem wedgeLeftTwoForm_zero_right (n : ℕ) (β : Omega R S 2) :
    wedgeLeftTwoForm R S n β (0 : Omega R S n) = 0 := by
  match n with
  | 0 => simp [wedgeLeftTwoForm_zero]
  | n + 1 =>
    apply Subtype.ext
    change (β : ExteriorAlgebra S (Ω[S⁄R])) * 0 = 0
    exact mul_zero _

theorem wedgeLeftTwoForm_zero_left (n : ℕ) (ω : Omega R S n) :
    wedgeLeftTwoForm R S n (0 : Omega R S 2) ω = 0 := by
  match n with
  | 0 => simp [wedgeLeftTwoForm_zero]
  | n + 1 =>
    apply Subtype.ext
    change (0 : ExteriorAlgebra S (Ω[S⁄R])) * (ω : ExteriorAlgebra S (Ω[S⁄R])) = 0
    exact zero_mul _

/-- `ιMulti` into `Omega`, using `zeroEquiv` in degree 0. -/
noncomputable def iotaMultiOmega (n : ℕ) (v : Fin n → Ω[S⁄R]) : Omega R S n :=
  match n with
  | 0 => zeroEquiv S (Ω[S⁄R]) (ιMulti S 0 v)
  | n + 1 => ιMulti S (n + 1) v

@[simp] theorem iotaMultiOmega_zero (v : Fin 0 → Ω[S⁄R]) :
    iotaMultiOmega R S 0 v = (1 : S) :=
  zeroEquiv_ιMulti (R := S) (M := Ω[S⁄R]) v

@[simp] theorem iotaMultiOmega_succ (n : ℕ) (v : Fin (n + 1) → Ω[S⁄R]) :
    iotaMultiOmega R S (n + 1) v = ιMulti S (n + 1) v := rfl

theorem iotaMultiOmega_update_add (n : ℕ) (v : Fin n → Ω[S⁄R]) (i : Fin n)
    (x y : Ω[S⁄R]) :
    iotaMultiOmega R S n (Function.update v i (x + y)) =
      iotaMultiOmega R S n (Function.update v i x) +
        iotaMultiOmega R S n (Function.update v i y) := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    simp [iotaMultiOmega_succ, AlternatingMap.map_update_add]

theorem iotaMultiOmega_update_smul (n : ℕ) (v : Fin n → Ω[S⁄R]) (i : Fin n)
    (t : S) (x : Ω[S⁄R]) :
    iotaMultiOmega R S n (Function.update v i (t • x)) =
      t • iotaMultiOmega R S n (Function.update v i x) := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    simp [iotaMultiOmega_succ, AlternatingMap.map_update_smul]

/-- Value of the jet wedge: `α₁ ∧ ⋯ ∧ α_{n+1}`. -/
noncomputable def jetWedgeVal (n : ℕ) (v : Fin (n + 1) → Jet R S 0) : Omega R S (n + 1) :=
  ιMulti S (n + 1) fun i => oneEquiv S (Ω[S⁄R]) (v i).val

/-- Derivative of the jet wedge: `Σᵢ (-1)^i βᵢ ∧ (α̂ᵢ)`. -/
noncomputable def jetWedgeDer (n : ℕ) (v : Fin (n + 1) → Jet R S 0) : Omega R S (n + 2) :=
  ∑ i : Fin (n + 1),
    ((-1 : S) ^ (i : ℕ)) •
      wedgeLeftTwoForm R S n (v i).der
        (iotaMultiOmega R S n fun j =>
          oneEquiv S (Ω[S⁄R]) (i.removeNth (fun k => (v k).val) j))

/-- Combined jet-wedge on vectors. -/
noncomputable def jetWedgeOnVectors (n : ℕ) (v : Fin (n + 1) → Jet R S 0) : Jet R S n where
  val := jetWedgeVal R S n v
  der := jetWedgeDer R S n v

/-- For `n = 0` the jet wedge of a single jet is that jet. -/
theorem jetWedgeOnVectors_zero (j : Jet R S 0) :
    jetWedgeOnVectors R S 0 (fun _ : Fin 1 => j) = j := by
  refine Jet.ext ?_ ?_
  · dsimp [jetWedgeOnVectors, jetWedgeVal]
    have h :=
      oneEquiv_ιMulti (R := S) (M := Ω[S⁄R]) (fun _ : Fin 1 => oneEquiv S (Ω[S⁄R]) j.val)
    exact (oneEquiv S (Ω[S⁄R])).injective h
  · dsimp [jetWedgeOnVectors, jetWedgeDer]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      iotaMultiOmega_zero, wedgeLeftTwoForm_zero]
    rw [show ((0 : Fin 1) : ℕ) = 0 from rfl, pow_zero, one_smul, one_smul]

/-- The jet wedge as an `S`-alternating map `(Jet 0)^{n+1} → Jet n`.

The `map_update_smul` field uses the *twisted* `S`-action on both domain and codomain;
the Leibniz correction `ds ∧ α` in the domain produces exactly the twisted correction
`ds ∧ val` in the codomain. -/
private theorem jetWedgeVal_update_add (n : ℕ) (v : Fin (n + 1) → Jet R S 0)
    (i : Fin (n + 1)) (x y : Jet R S 0) :
    jetWedgeVal R S n (Function.update v i (x + y)) =
      jetWedgeVal R S n (Function.update v i x) +
        jetWedgeVal R S n (Function.update v i y) := by
  dsimp [jetWedgeVal]
  have hvals :
      (fun k => oneEquiv S (Ω[S⁄R]) (Function.update v i (x + y) k).val) =
        Function.update (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) i
          (oneEquiv S (Ω[S⁄R]) x.val + oneEquiv S (Ω[S⁄R]) y.val) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self, Jet.add_val, map_add]
    · simp only [Function.update_of_ne hk]
  have hx :
      (fun k => oneEquiv S (Ω[S⁄R]) (Function.update v i x k).val) =
        Function.update (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) i
          (oneEquiv S (Ω[S⁄R]) x.val) := by
    funext k
    by_cases hk : k = i <;> simp [hk, Function.update_self, Function.update_of_ne]
  have hy :
      (fun k => oneEquiv S (Ω[S⁄R]) (Function.update v i y k).val) =
        Function.update (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) i
          (oneEquiv S (Ω[S⁄R]) y.val) := by
    funext k
    by_cases hk : k = i <;> simp [hk, Function.update_self, Function.update_of_ne]
  rw [hvals, hx, hy, AlternatingMap.map_update_add]

/-- After removing index `i`, an update at a different index `i.succAbove z` becomes
an update of the removed tuple at `z`. -/
private theorem removeNth_val_update_succAbove (n : ℕ) [DecidableEq (Fin (n + 1))]
    [DecidableEq (Fin n)] (v : Fin (n + 1) → Jet R S 0)
    (i : Fin (n + 1)) (z : Fin n) (w : Jet R S 0) :
    (fun j => oneEquiv S (Ω[S⁄R])
        (i.removeNth (fun k => (Function.update v (i.succAbove z) w k).val) j)) =
      Function.update
        (fun j => oneEquiv S (Ω[S⁄R]) (i.removeNth (fun k => (v k).val) j)) z
        (oneEquiv S (Ω[S⁄R]) w.val) := by
  funext j
  simp only [Fin.removeNth]
  by_cases hj : j = z
  · subst hj
    simp [Function.update_self]
  · have hne : i.succAbove j ≠ i.succAbove z := (Fin.succAbove_right_injective).ne hj
    simp [Function.update_of_ne hj, Function.update_of_ne hne]

/-- Additivity of `jetWedgeDer` in one slot. -/
private theorem jetWedgeDer_update_add (n : ℕ) (v : Fin (n + 1) → Jet R S 0)
    (i₀ : Fin (n + 1)) (x y : Jet R S 0) :
    jetWedgeDer R S n (Function.update v i₀ (x + y)) =
      jetWedgeDer R S n (Function.update v i₀ x) +
        jetWedgeDer R S n (Function.update v i₀ y) := by
  dsimp [jetWedgeDer]
  simp_rw [← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  by_cases hi : i = i₀
  · subst hi
    -- Removing the updated slot: remaining vals are independent of the update.
    have hrem (w : Jet R S 0) :
        (fun j => oneEquiv S (Ω[S⁄R])
            (i.removeNth (fun k => (Function.update v i w k).val) j)) =
          (fun j => oneEquiv S (Ω[S⁄R]) (i.removeNth (fun k => (v k).val) j)) := by
      funext j
      simp [Fin.removeNth]
    simp_rw [Function.update_self, Jet.add_der, hrem]
    exact wedgeLeftTwoForm_add_left R S n x.der y.der _
  · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    simp_rw [Function.update_of_ne hi, removeNth_val_update_succAbove, Jet.add_val, map_add]
    rw [iotaMultiOmega_update_add, wedgeLeftTwoForm_add_right]

theorem derivScalarWedge_ιMulti (n : ℕ) (s : S) (v : Fin (n + 1) → Ω[S⁄R]) :
    derivScalarWedge R S n s (ιMulti S (n + 1) v) =
      ιMulti S (n + 2) (Fin.cons (KaehlerDifferential.DLinearMap R S s) v) :=
  wedgeLeftVectorLM_apply_ιMulti R S n _ v

/-- `oneEquiv.symm` recovers the length-1 exterior monomial. -/
private theorem oneEquiv_symm_eq_ιMulti (a : Ω[S⁄R]) :
    (oneEquiv S (Ω[S⁄R])).symm a = ιMulti S 1 (fun _ => a) := by
  apply (oneEquiv S (Ω[S⁄R])).injective
  simp [oneEquiv_ιMulti]

/-- Product of a length-2 and length-`n` monomial is the concatenated monomial. -/
private theorem wedgeLeftTwoForm_ιMulti (n : ℕ) (a b : Ω[S⁄R]) (v : Fin n → Ω[S⁄R]) :
    wedgeLeftTwoForm R S n (ιMulti S 2 (Fin.cons a fun _ => b)) (iotaMultiOmega R S n v) =
      ιMulti S (n + 2) (Fin.cons a (Fin.cons b v)) := by
  match n with
  | 0 =>
    simp only [iotaMultiOmega_zero, wedgeLeftTwoForm_zero, one_smul]
    congr 1
    ext i; fin_cases i <;> rfl
  | n + 1 =>
    apply Subtype.ext
    change
        (ιMulti S 2 (Fin.cons a fun _ => b) : ExteriorAlgebra S (Ω[S⁄R])) *
          (ιMulti S (n + 1) v : ExteriorAlgebra S (Ω[S⁄R])) =
        (ιMulti S (n + 1 + 2) (Fin.cons a (Fin.cons b v)) : ExteriorAlgebra S (Ω[S⁄R]))
    simp only [exteriorPower.ιMulti_apply_coe]
    -- Expand both sides as `ι a * ι b * ιMulti v` via `ιMulti_succ_apply`.
    have htail_ab : Matrix.vecTail (Fin.cons a fun _ : Fin 1 => b) = fun _ : Fin 1 => b := rfl
    have htail_a : Matrix.vecTail (Fin.cons a (Fin.cons b v)) = Fin.cons b v := rfl
    have htail_b : Matrix.vecTail (Fin.cons b v) = v := rfl
    rw [ExteriorAlgebra.ιMulti_succ_apply (v := Fin.cons a fun _ => b), htail_ab,
      ExteriorAlgebra.ιMulti_succ_apply (v := fun _ : Fin 1 => b),
      ExteriorAlgebra.ιMulti_zero_apply, mul_one, Fin.cons_zero,
      ExteriorAlgebra.ιMulti_succ_apply (v := Fin.cons a (Fin.cons b v)), htail_a, Fin.cons_zero,
      ExteriorAlgebra.ιMulti_succ_apply (v := Fin.cons b v), htail_b, Fin.cons_zero, mul_assoc]

/-- Convert the `(-1)^i • _` scalar from `map_insertNth` into an `S`-smul. -/
private theorem neg_one_pow_smul_eq_smul {M : Type*} [AddCommGroup M] [Module S M]
    (i : ℕ) (m : M) :
    ((-1) ^ i : ℤ) • m = ((-1 : S) ^ i) • m := by
  rw [← Int.cast_smul_eq_zsmul (R := S), Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Insertion identity:
`ds ∧ (update u i a) = (-1)^i • (ds ∧ a) ∧ removeNthᵢ`. -/
private theorem derivScalarWedge_ιMulti_update (n : ℕ) [DecidableEq (Fin (n + 1))]
    (s : S) (u : Fin (n + 1) → Ω[S⁄R]) (i : Fin (n + 1)) (a : Ω[S⁄R]) :
    derivScalarWedge R S n s (ιMulti S (n + 1) (Function.update u i a)) =
      ((-1 : S) ^ (i : ℕ)) •
        wedgeLeftTwoForm R S n
          (derivScalarWedge R S 0 s ((oneEquiv S (Ω[S⁄R])).symm a))
          (iotaMultiOmega R S n (i.removeNth u)) := by
  have hα : (oneEquiv S (Ω[S⁄R])).symm a = ιMulti S 1 (fun _ => a) :=
    oneEquiv_symm_eq_ιMulti R S a
  have h2 : derivScalarWedge R S 0 s ((oneEquiv S (Ω[S⁄R])).symm a) =
      ιMulti S 2 (Fin.cons (KaehlerDifferential.DLinearMap R S s) fun _ => a) := by
    rw [hα, derivScalarWedge_ιMulti]
  rw [h2]
  -- Avoid `DecidableEq` mismatch: prove `update = insertNth` with the ambient instance.
  have hupd : Function.update u i a = i.insertNth a (i.removeNth u) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [Function.update_self, Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
      simp
  rw [hupd, AlternatingMap.map_insertNth (ιMulti S (n + 1)) i a (i.removeNth u)]
  -- Normalize `(-1)^i • _` to an explicit `S`-smul (handles both `S`- and `ℤ`-smul).
  have hsign :
      (-1) ^ (i : ℕ) • ιMulti S (n + 1) (Matrix.vecCons a (i.removeNth u)) =
        ((-1 : S) ^ (i : ℕ)) • ιMulti S (n + 1) (Matrix.vecCons a (i.removeNth u)) := by
    first
    | rfl
    | rw [← Int.cast_smul_eq_zsmul (R := S), Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hsign, derivScalarWedge_smul_form (R := R) (S := S) n s ((-1 : S) ^ (i : ℕ)),
    derivScalarWedge_ιMulti]
  -- `Matrix.vecCons = Fin.cons` on function tuples
  rw [show Matrix.vecCons a (i.removeNth u) = Fin.cons a (i.removeNth u) from rfl,
    ← wedgeLeftTwoForm_ιMulti R S n (KaehlerDifferential.DLinearMap R S s) a (i.removeNth u)]

/-- Left-wedge by a fixed 2-form, as an `S`-linear map. -/
noncomputable def wedgeLeftTwoFormLM (n : ℕ) (β : Omega R S 2) :
    Omega R S n →ₗ[S] Omega R S (n + 2) where
  toFun := wedgeLeftTwoForm R S n β
  map_add' := wedgeLeftTwoForm_add_right R S n β
  map_smul' t ω := by
    simp only [RingHom.id_apply, wedgeLeftTwoForm_smul_right]

private theorem jetWedgeVal_update_smul (n : ℕ) [DecidableEq (Fin (n + 1))]
    (v : Fin (n + 1) → Jet R S 0) (i : Fin (n + 1)) (s : S) (x : Jet R S 0) :
    jetWedgeVal R S n (Function.update v i (s • x)) =
      s • jetWedgeVal R S n (Function.update v i x) := by
  dsimp [jetWedgeVal]
  have h :
      (fun k => oneEquiv S (Ω[S⁄R]) (Function.update v i (s • x) k).val) =
        Function.update (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) i
          (s • oneEquiv S (Ω[S⁄R]) x.val) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp [Function.update_self, Jet.smul_val, map_smul]
    · simp [Function.update_of_ne hk]
  have hx :
      (fun k => oneEquiv S (Ω[S⁄R]) (Function.update v i x k).val) =
        Function.update (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) i
          (oneEquiv S (Ω[S⁄R]) x.val) := by
    funext k
    by_cases hk : k = i <;> simp [hk, Function.update_self, Function.update_of_ne]
  rw [h, hx, AlternatingMap.map_update_smul]

/-- Twisted `S`-linearity of `jetWedgeDer` in one slot.

Takes an explicit `DecidableEq` so it matches the instance in `AlternatingMap` fields. -/
private theorem jetWedgeDer_update_smul (n : ℕ) [DecidableEq (Fin (n + 1))]
    (v : Fin (n + 1) → Jet R S 0) (i₀ : Fin (n + 1)) (s : S) (x : Jet R S 0) :
    jetWedgeDer R S n (Function.update v i₀ (s • x)) =
      s • jetWedgeDer R S n (Function.update v i₀ x) +
        derivScalarWedge R S n s (jetWedgeVal R S n (Function.update v i₀ x)) := by
  have hrem0 (w : Jet R S 0) :
      (fun j => oneEquiv S (Ω[S⁄R])
          (i₀.removeNth (fun k => (Function.update v i₀ w k).val) j)) =
        (fun j => oneEquiv S (Ω[S⁄R]) (i₀.removeNth (fun k => (v k).val) j)) := by
    funext j; simp [Fin.removeNth]
  have hcorr :
      derivScalarWedge R S n s (jetWedgeVal R S n (Function.update v i₀ x)) =
        ((-1 : S) ^ (i₀ : ℕ)) •
          wedgeLeftTwoForm R S n (derivScalarWedge R S 0 s x.val)
            (iotaMultiOmega R S n fun j =>
              oneEquiv S (Ω[S⁄R]) (i₀.removeNth (fun k => (v k).val) j)) := by
    dsimp only [jetWedgeVal]
    have hvals :
        (fun k => oneEquiv S (Ω[S⁄R]) (Function.update v i₀ x k).val) =
          Function.update (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) i₀
            (oneEquiv S (Ω[S⁄R]) x.val) := by
      funext k
      by_cases hk : k = i₀ <;> simp [hk, Function.update_self, Function.update_of_ne]
    rw [hvals]
    have h :=
      derivScalarWedge_ιMulti_update (R := R) (S := S) n s
        (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) i₀ (oneEquiv S (Ω[S⁄R]) x.val)
    convert h <;> first | rw [LinearEquiv.symm_apply_apply] | rfl
  let term (w : Jet R S 0) (i : Fin (n + 1)) : Omega R S (n + 2) :=
    ((-1 : S) ^ (i : ℕ)) •
      wedgeLeftTwoForm R S n (Function.update v i₀ w i).der
        (iotaMultiOmega R S n fun j =>
          oneEquiv S (Ω[S⁄R])
            (i.removeNth (fun k => (Function.update v i₀ w k).val) j))
  have hterm (i : Fin (n + 1)) :
      term (s • x) i =
        s • term x i +
          if i = i₀ then
            ((-1 : S) ^ (i₀ : ℕ)) •
              wedgeLeftTwoForm R S n (derivScalarWedge R S 0 s x.val)
                (iotaMultiOmega R S n fun j =>
                  oneEquiv S (Ω[S⁄R]) (i₀.removeNth (fun k => (v k).val) j))
          else 0 := by
    by_cases hi : i = i₀
    · subst hi
      simp only [term, Function.update_self, Jet.smul_der, hrem0, ↓reduceIte]
      rw [wedgeLeftTwoForm_add_left, wedgeLeftTwoForm_smul_left, smul_add, smul_comm s]
    · simp only [term, hi, ↓reduceIte, add_zero]
      obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
      -- Rewrite removeNth-of-update to update-of-removeNth on both sides.
      rw [removeNth_val_update_succAbove, removeNth_val_update_succAbove]
      simp only [Function.update_of_ne hi, Jet.smul_val, map_smul]
      rw [iotaMultiOmega_update_smul, wedgeLeftTwoForm_smul_right, smul_comm]
  dsimp only [jetWedgeDer]
  change ∑ i, term (s • x) i =
      s • ∑ i, term x i +
        derivScalarWedge R S n s (jetWedgeVal R S n (Function.update v i₀ x))
  simp_rw [hterm, Finset.sum_add_distrib, Finset.smul_sum]
  rw [hcorr]
  congr 1
  exact (Finset.sum_ite_eq' _ _ _).trans (if_pos (Finset.mem_univ i₀))

noncomputable def jetWedgeAlternating (n : ℕ) :
    Jet R S 0 [⋀^Fin (n + 1)]→ₗ[S] Jet R S n where
  toFun := jetWedgeOnVectors R S n
  map_update_add' v i x y := by
    refine Jet.ext ?_ ?_
    · dsimp [jetWedgeOnVectors]
      convert jetWedgeVal_update_add R S n v i x y
    · dsimp [jetWedgeOnVectors]
      convert jetWedgeDer_update_add R S n v i x y
  map_update_smul' v i s x := by
    refine Jet.ext ?_ ?_
    · dsimp [jetWedgeOnVectors]
      convert jetWedgeVal_update_smul R S n v i s x
    · dsimp [jetWedgeOnVectors]
      simpa [Jet.smul_der, jetWedgeOnVectors, derivScalarWedge] using
        jetWedgeDer_update_smul (R := R) (S := S) n v i s x
  map_eq_zero_of_eq' v i j hv hij := by
    refine Jet.ext ?_ ?_
    · dsimp [jetWedgeOnVectors, jetWedgeVal]
      have hval : (v i).val = (v j).val := congrArg Jet.val hv
      have h :
          (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) i =
            (fun k => oneEquiv S (Ω[S⁄R]) (v k).val) j := by
        simp [hval]
      exact (ιMulti S (n + 1)).map_eq_zero_of_eq _ h hij
    · dsimp [jetWedgeOnVectors, jetWedgeDer]
      -- `Fin 1` has no distinct indices.
      match n with
      | 0 =>
        fin_cases i; fin_cases j; exact (hij rfl).elim
      | n + 1 =>
        let vals : Fin (n + 2) → Ω[S⁄R] := fun k => oneEquiv S (Ω[S⁄R]) (v k).val
        have hvals : vals i = vals j := by simp [vals, congrArg Jet.val hv]
        have hder : (v i).der = (v j).der := congrArg Jet.der hv
        -- Alternating map `w ↦ βᵢ ∧ (ιMulti w)`.
        let f : Ω[S⁄R] [⋀^Fin (n + 1)]→ₗ[S] Omega R S (n + 3) :=
          (wedgeLeftTwoFormLM R S (n + 1) (v i).der).compAlternatingMap (ιMulti S (n + 1))
        -- `map_removeNth` cancellation (may be `ℤ`-smul); normalize to `S`-smul.
        have hpair : ((-1 : S) ^ (i : ℕ)) • f (i.removeNth vals) +
            ((-1 : S) ^ (j : ℕ)) • f (j.removeNth vals) = 0 := by
          have h :=
            AlternatingMap.neg_one_pow_smul_map_removeNth_add_eq_zero_of_eq
              (R := S) (f := f) (v := vals) hvals hij
          convert h using 2
          · first
            | rfl
            | rw [← Int.cast_smul_eq_zsmul (R := S), Int.cast_pow, Int.cast_neg, Int.cast_one]
          · first
            | rfl
            | rw [← Int.cast_smul_eq_zsmul (R := S), Int.cast_pow, Int.cast_neg, Int.cast_one]
        -- Other summands vanish: removing a third index still leaves the equal pair.
        have hother (k : Fin (n + 2)) (hki : k ≠ i) (hkj : k ≠ j) :
            ((-1 : S) ^ (k : ℕ)) •
                wedgeLeftTwoForm R S (n + 1) (v k).der
                  (iotaMultiOmega R S (n + 1) (k.removeNth vals)) = 0 := by
          obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hki)
          obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hkj)
          have hij' : i' ≠ j' := by
            intro heq
            exact hij (by rw [← hi', ← hj', heq])
          have hι : iotaMultiOmega R S (n + 1) (k.removeNth vals) = 0 := by
            refine (ιMulti S (n + 1)).map_eq_zero_of_eq (k.removeNth vals) ?_ hij'
            simp only [Fin.removeNth, hi', hj', hvals]
          rw [hι, wedgeLeftTwoForm_zero_right, smul_zero]
        have hf (k : Fin (n + 2)) :
            f (k.removeNth vals) =
              wedgeLeftTwoForm R S (n + 1) (v i).der
                (ιMulti S (n + 1) (k.removeNth vals)) :=
          LinearMap.compAlternatingMap_apply _ _ _
        -- Collapse the sum to the `{i, j}` pair, then cancel.
        have hsum :
            (∑ k : Fin (n + 2),
                ((-1 : S) ^ (k : ℕ)) •
                  wedgeLeftTwoForm R S (n + 1) (v k).der
                    (iotaMultiOmega R S (n + 1) (k.removeNth vals))) =
              ((-1 : S) ^ (i : ℕ)) • f (i.removeNth vals) +
                ((-1 : S) ^ (j : ℕ)) • f (j.removeNth vals) := by
          refine (Fintype.sum_eq_add i j hij fun k ⟨hki, hkj⟩ => hother k hki hkj).trans ?_
          simp only [iotaMultiOmega_succ, hf, ← hder]
        -- Identify `jetWedgeDer` with the sum over `vals`.
        have hder_eq :
            (∑ k : Fin (n + 2),
                ((-1 : S) ^ (k : ℕ)) •
                  wedgeLeftTwoForm R S (n + 1) (v k).der
                    (iotaMultiOmega R S (n + 1) fun t =>
                      oneEquiv S (Ω[S⁄R]) (k.removeNth (fun u => (v u).val) t))) =
              ∑ k : Fin (n + 2),
                ((-1 : S) ^ (k : ℕ)) •
                  wedgeLeftTwoForm R S (n + 1) (v k).der
                    (iotaMultiOmega R S (n + 1) (k.removeNth vals)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 2
        exact hder_eq.trans <| hsum.trans hpair

/-- Linear map `⋀^{n+1}(Jet 0) → Jet n` from the alternating jet wedge. -/
noncomputable def jetWedgeLM (n : ℕ) :
    ↥(⋀[S]^(n + 1) (Jet R S 0)) →ₗ[S] Jet R S n :=
  alternatingMapLinearEquiv (jetWedgeAlternating R S n)

@[simp]
theorem jetWedgeLM_ιMulti (n : ℕ) (v : Fin (n + 1) → Jet R S 0) :
    jetWedgeLM R S n (ιMulti S (n + 1) v) = jetWedgeOnVectors R S n v :=
  alternatingMapLinearEquiv_apply_ιMulti _ _

/-- The true exterior derivative on `(n+1)`-forms, via
`Ω^{n+1} --map jetOfKaehler→ ⋀^{n+1}(Jet 0) --jetWedge→ Jet n --der→ Ω^{n+2}`.

`R`-linear by construction (the der projection kills the `algebraMap` Leibniz defect). -/
noncomputable def exteriorDerivSuccJetLM (n : ℕ) :
    Omega R S (n + 1) →ₗ[R] Omega R S (n + 2) :=
  (jetDerLM R S n).comp <|
    LinearMap.restrictScalars R <|
      (jetWedgeLM R S n).comp (exteriorPower.map (n + 1) (jetOfKaehler R S))

theorem exteriorDerivSuccJetLM_apply_ιMulti (n : ℕ) (v : Fin (n + 1) → Ω[S⁄R]) :
    exteriorDerivSuccJetLM R S n (ιMulti S (n + 1) v) =
      (jetWedgeOnVectors R S n (fun i => jetOfKaehler R S (v i))).der := by
  simp only [exteriorDerivSuccJetLM, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    jetWedgeLM_ιMulti, exteriorPower.map_apply_ιMulti]
  rfl

/-- On degree 1, the jet-wedge construction recovers `exteriorDerivOneLM`. -/
theorem exteriorDerivSuccJetLM_zero :
    exteriorDerivSuccJetLM R S 0 = exteriorDerivOneLM R S := by
  ext ω
  let v : Fin 1 → Ω[S⁄R] := fun _ => oneEquiv S (Ω[S⁄R]) ω
  have hrep : ιMulti S 1 v = ω :=
    (oneEquiv S (Ω[S⁄R])).injective (oneEquiv_ιMulti (R := S) (M := Ω[S⁄R]) v)
  rw [← hrep, exteriorDerivSuccJetLM_apply_ιMulti]
  have hv : (fun i => jetOfKaehler R S (v i)) = fun _ => jetOfKaehler R S (v 0) :=
    funext fun i => by fin_cases i; rfl
  rw [hv, jetWedgeOnVectors_zero, exteriorDerivOneLM_apply]
  simp only [jetOfOneForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [oneEquiv_ιMulti (R := S) (M := Ω[S⁄R]) v]

/-- Jet wedge of exact Kähler jets `(Dgᵢ, 0)` has vanishing der component. -/
private theorem jetWedgeOnVectors_exact_der (n : ℕ) (g : Fin (n + 1) → S) :
    (jetWedgeOnVectors R S n fun i =>
        (⟨exteriorDerivZero R S (g i), 0⟩ : Jet R S 0)).der = 0 := by
  dsimp [jetWedgeOnVectors, jetWedgeDer]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [wedgeLeftTwoForm_zero_left]

/-- Jet wedge of exact Kähler jets recovers the exact wedge in the val component. -/
private theorem jetWedgeOnVectors_exact_val (n : ℕ) (g : Fin (n + 1) → S) :
    (jetWedgeOnVectors R S n fun i =>
        (⟨exteriorDerivZero R S (g i), 0⟩ : Jet R S 0)).val =
      ιMulti S (n + 1) fun i => KaehlerDifferential.DLinearMap R S (g i) := by
  dsimp [jetWedgeOnVectors, jetWedgeVal]
  congr 1
  funext i
  -- `exteriorDerivZero t = oneEquiv.symm (D t)`
  dsimp [exteriorDerivZero]
  exact (oneEquiv S (Ω[S⁄R])).apply_symm_apply _

/-- On monomials `s · Dg₀ ∧ ⋯ ∧ Dgₙ`, the jet `d` is the classical Leibniz value
`Ds ∧ Dg₀ ∧ ⋯ ∧ Dgₙ`. -/
theorem exteriorDerivSuccJetLM_monomial (n : ℕ) (s : S) (g : Fin (n + 1) → S) :
    exteriorDerivSuccJetLM R S n (monomialForm R S (n + 1) s g) =
      exteriorDerivMonomial R S (n + 1) s g := by
  have hω : monomialForm R S (n + 1) s g =
      s • ιMulti S (n + 1) fun i => KaehlerDifferential.DLinearMap R S (g i) := by
    simp only [monomialForm, exactWedge]
  rw [hω]
  -- Unfold and use `S`-linearity of `map jetOfKaehler` and `jetWedgeLM`.
  simp only [exteriorDerivSuccJetLM, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [map_smul (exteriorPower.map (n + 1) (jetOfKaehler R S)),
    map_smul (jetWedgeLM R S n), jetDerLM_apply, Jet.smul_der,
    exteriorPower.map_apply_ιMulti, jetWedgeLM_ιMulti]
  -- Exact jets have der = 0, so the twisted action contributes only `ds ∧ val`.
  have hjets :
      (jetOfKaehler R S ∘ fun i => KaehlerDifferential.DLinearMap R S (g i)) =
        fun i => (⟨exteriorDerivZero R S (g i), 0⟩ : Jet R S 0) := by
    funext i; exact jetOfKaehler_D R S (g i)
  rw [hjets, jetWedgeOnVectors_exact_der, jetWedgeOnVectors_exact_val, smul_zero, zero_add,
    derivScalarWedge_ιMulti]
  -- `ιMulti (cons Ds (D∘g)) = exteriorDerivMonomial`
  simp only [exteriorDerivMonomial, exactWedge]
  congr 1
  ext i
  cases i using Fin.cases <;> simp [Fin.cons]

/-- `d` vanishes on pure exact wedges `Dg₀ ∧ ⋯ ∧ Dgₙ`. -/
theorem exteriorDerivSuccJetLM_ιMulti_D (n : ℕ) (g : Fin (n + 1) → S) :
    exteriorDerivSuccJetLM R S n
      (ιMulti S (n + 1) fun i => KaehlerDifferential.DLinearMap R S (g i)) = 0 := by
  rw [exteriorDerivSuccJetLM_apply_ιMulti]
  have hjets :
      (fun i => jetOfKaehler R S (KaehlerDifferential.DLinearMap R S (g i))) =
        fun i => (⟨exteriorDerivZero R S (g i), 0⟩ : Jet R S 0) := by
    funext i; exact jetOfKaehler_D R S (g i)
  rw [hjets, jetWedgeOnVectors_exact_der]

theorem exteriorDerivSuccJetLM_exactWedge (n : ℕ) (g : Fin (n + 1) → S) :
    exteriorDerivSuccJetLM R S n (exactWedge R S (n + 1) g) = 0 := by
  simpa [exactWedge] using exteriorDerivSuccJetLM_ιMulti_D R S n g

/-- `d²` vanishes on monomials: `d(d(s · Dg₀ ∧ ⋯ ∧ Dgₙ)) = d(Ds ∧ Dg₀ ∧ ⋯) = 0`. -/
theorem exteriorDerivSuccJetLM_comp_monomial (n : ℕ) (s : S) (g : Fin (n + 1) → S) :
    exteriorDerivSuccJetLM R S (n + 1)
        (exteriorDerivSuccJetLM R S n (monomialForm R S (n + 1) s g)) = 0 := by
  rw [exteriorDerivSuccJetLM_monomial, exteriorDerivMonomial]
  exact exteriorDerivSuccJetLM_exactWedge R S (n + 1) (Fin.cons s g)

/-- Exact wedges of `D gᵢ` span `Ω^{n+1}` as an `S`-module. -/
theorem span_exactWedge_eq_top (n : ℕ) :
    Submodule.span S
        (Set.range fun g : Fin (n + 1) → S => exactWedge R S (n + 1) g) = ⊤ := by
  have h :=
    ιMulti_span_of_span (R := S) (M := Ω[S⁄R]) (n := n + 1)
      (KaehlerDifferential.span_range_derivation R S)
  refine Eq.trans ?_ h
  congr 1
  ext ω
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun i => KaehlerDifferential.DLinearMap R S (g i), ?_, ?_⟩
    · intro y hy
      obtain ⟨i, rfl⟩ := hy
      exact ⟨g i, rfl⟩
    · simp [exactWedge]
  · rintro ⟨a, ha, rfl⟩
    choose g hg using fun i => ha (Set.mem_range_self i)
    refine ⟨g, ?_⟩
    simp only [exactWedge]
    congr 1
    funext i
    -- `hg i : D (g i) = a i`; `D` and `DLinearMap` agree
    simpa [KaehlerDifferential.DLinearMap_apply, KaehlerDifferential.D_apply] using hg i

/-- Monomials `s · Dg₀ ∧ ⋯ ∧ Dgₙ` span `Ω^{n+1}` as an `R`-module. -/
theorem span_monomialForm_eq_top (n : ℕ) :
    Submodule.span R
        {ω : Omega R S (n + 1) |
          ∃ (s : S) (g : Fin (n + 1) → S), ω = monomialForm R S (n + 1) s g} = ⊤ := by
  let gens : Set (Omega R S (n + 1)) :=
    {ω | ∃ (s : S) (g : Fin (n + 1) → S), ω = monomialForm R S (n + 1) s g}
  have gens_smul (t : S) {x : Omega R S (n + 1)} (hx : x ∈ gens) : t • x ∈ gens := by
    obtain ⟨s, g, rfl⟩ := hx
    exact ⟨t * s, g, by simp [monomialForm, mul_smul]⟩
  haveI := Omega.isScalarTower R S (n + 1)
  have span_smul (t : S) {x : Omega R S (n + 1)}
      (hx : x ∈ Submodule.span R gens) : t • x ∈ Submodule.span R gens := by
    refine Submodule.span_induction
      (p := fun (y : Omega R S (n + 1)) (_ : y ∈ Submodule.span R gens) =>
        t • y ∈ Submodule.span R gens)
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span (gens_smul t hy)
    · simp
    · intro u v _ _ hu hv
      rw [smul_add]; exact add_mem hu hv
    · intro r y _ hy
      -- `t • (r • y) = r • (t • y)` via the tower `R → S → Omega`
      convert Submodule.smul_mem (Submodule.span R gens) r hy using 1
      calc
        t • r • y
            = t • (algebraMap R S r) • y := by
              rw [IsScalarTower.algebraMap_smul (A := S) (M := Omega R S (n + 1))]
        _ = (t * algebraMap R S r) • y := smul_smul _ _ _
        _ = (algebraMap R S r * t) • y := by rw [mul_comm]
        _ = (algebraMap R S r) • t • y := (smul_smul _ _ _).symm
        _ = r • t • y := by
              rw [IsScalarTower.algebraMap_smul (A := S) (M := Omega R S (n + 1))]
  -- Exact wedges `S`-span, and each is a monomial; `span R gens` is `S`-stable.
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span S
      (Set.range fun g : Fin (n + 1) → S => exactWedge R S (n + 1) g) := by
    rw [span_exactWedge_eq_top]; trivial
  refine Submodule.span_induction
    (p := fun (y : Omega R S (n + 1)) (_ : y ∈ _) => y ∈ Submodule.span R gens)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨1, g, by simp [monomialForm]⟩
  · exact zero_mem _
  · intro u v _ _ hu hv; exact add_mem hu hv
  · intro t y _ hy; exact span_smul t hy

/-- `d² = 0` in positive degree: both differentials are jet exterior derivatives. -/
theorem exteriorDerivSuccJetLM_comp_succ (n : ℕ) :
    (exteriorDerivSuccJetLM R S (n + 1)).comp (exteriorDerivSuccJetLM R S n) = 0 := by
  refine (Submodule.linearMap_eq_zero_iff_of_span_eq_top _
      (span_monomialForm_eq_top R S n)).2 ?_
  rintro ⟨ω, hω⟩
  obtain ⟨s, g, rfl⟩ := hω
  exact exteriorDerivSuccJetLM_comp_monomial R S n s g

end DeRham
