import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Algebra.Homology.HomologicalComplex

noncomputable section

open scoped TensorProduct

namespace DeRham

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- `Ω^0_{S/R} = S`. -/
abbrev Omega0 := S

/-- `Ω^n_{S/R}` as the n-th exterior power of Kähler differentials. For `n = 0` we use `S`. -/
@[reducible]
def Omega : ℕ → Type _
  | 0 => S
  | n + 1 => ↥(⋀[S]^(n + 1) (Ω[S⁄R]))

@[reducible]
noncomputable def Omega.addCommGroup' : (n : ℕ) → AddCommGroup (Omega R S n)
  | 0 => inferInstanceAs (AddCommGroup S)
  | n + 1 => inferInstanceAs (AddCommGroup ↥(⋀[S]^(n + 1) (Ω[S⁄R])))

noncomputable instance Omega.addCommGroup (n : ℕ) : AddCommGroup (Omega R S n) :=
  Omega.addCommGroup' R S n

@[reducible]
noncomputable def Omega.module' : (n : ℕ) → Module S (Omega R S n)
  | 0 => inferInstanceAs (Module S S)
  | n + 1 => inferInstanceAs (Module S ↥(⋀[S]^(n + 1) (Ω[S⁄R])))

noncomputable instance Omega.module (n : ℕ) : Module S (Omega R S n) :=
  Omega.module' R S n

@[reducible]
noncomputable def Omega.moduleR' : (n : ℕ) → Module R (Omega R S n)
  | 0 => inferInstanceAs (Module R S)
  | Nat.succ n => Module.compHom (↥(⋀[S]^(Nat.succ n) (Ω[S⁄R]))) (algebraMap R S)

noncomputable instance Omega.moduleR (n : ℕ) : Module R (Omega R S n) :=
  Omega.moduleR' R S n

noncomputable instance Omega.moduleR_succ (n : ℕ) : Module R (Omega R S (Nat.succ n)) :=
  Omega.moduleR' R S (Nat.succ n)

noncomputable instance Omega.isScalarTower_zero : IsScalarTower R S (Omega R S 0) :=
  inferInstanceAs (IsScalarTower R S S)

noncomputable instance Omega.isScalarTower_succ (n : ℕ) : IsScalarTower R S (Omega R S (Nat.succ n)) :=
  IsScalarTower.of_algebraMap_smul (A := S) (M := Omega R S (Nat.succ n)) fun _ _ => rfl

noncomputable instance Omega.isScalarTower (n : ℕ) : IsScalarTower R S (Omega R S n) :=
  match n with
  | 0 => inferInstanceAs (IsScalarTower R S (Omega R S 0))
  | m + 1 => inferInstanceAs (IsScalarTower R S (Omega R S (Nat.succ m)))

@[simp]
theorem Omega_one : Omega R S 1 = ↥(⋀[S]^1 (Ω[S⁄R])) := rfl

end DeRham
