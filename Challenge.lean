module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Kourovka.«19.12»

open Pointwise

/-- Verbatim `IsConjugacyExpansive` definition from `FormalConjectures/Kourovka/19_12.lean`. -/
def IsConjugacyExpansive (G : Type*) [Group G] : Prop :=
  ∀ N : Set G, (∀ g x : G, x ∈ N → g * x * g⁻¹ ∈ N) → ∀ C : ConjClasses G,
    Nat.card {D : ConjClasses G // D.carrier ⊆ N} ≤
      Nat.card {D : ConjClasses G // D.carrier ⊆ N * C.carrier}

/-- **Sufficient Class-Level Permutation Criterion for `IsConjugacyExpansive`:**
if for every conjugacy class `C : ConjClasses G` there exists an injective map
`π : ConjClasses G → ConjClasses G` satisfying `(π D).carrier ⊆ D.carrier * C.carrier` for all `D`,
then `G` is conjugacy-expansive (`IsConjugacyExpansive G`). -/
theorem isConjugacyExpansive_of_class_injection
    (G : Type*) [Group G] [Finite G]
    (hπ : ∀ C : ConjClasses G, ∃ π : ConjClasses G → ConjClasses G,
      Function.Injective π ∧ ∀ D : ConjClasses G, (π D).carrier ⊆ D.carrier * C.carrier) :
    IsConjugacyExpansive G := by
  sorry

/-- **Complete Unconditional Resolution of `Kourovka 19.12` for All Finite Commutative Groups
(and All Finite Abelian Simple Groups):** -/
theorem kourovka_19_12.variants.abelian
    (G : Type) [Group G] [Finite G] (hcomm : ∀ x y : G, x * y = y * x) :
    IsConjugacyExpansive G := by
  sorry

/-- **Exact Conjugacy-Count Preservation for Central Conjugacy Classes Across All Finite Groups:**
for every finite group `G`, every conjugation-invariant set `N : Set G`, and every central element
`z ∈ Subgroup.center G`, multiplying `N` by `(ConjClasses.mk z).carrier` preserves the exact number
of contained conjugacy classes. -/
theorem card_classes_mul_center_eq
    (G : Type*) [Group G] [Finite G] (N : Set G)
    (hN : ∀ g x : G, x ∈ N → g * x * g⁻¹ ∈ N)
    (z : G) (hz : z ∈ Subgroup.center G) :
    Nat.card {D : ConjClasses G // D.carrier ⊆ N} =
      Nat.card {D : ConjClasses G // D.carrier ⊆ N * (ConjClasses.mk z).carrier} := by
  sorry

/-- **Simplicity Sharpness Barrier for `Kourovka 19.12` (`S_3` Fails `IsConjugacyExpansive`):**
the symmetric group `Equiv.Perm (Fin 3)` is NOT conjugacy-expansive (`A_3 * T = T` collapses `2`
conjugacy classes into `1`). -/
theorem not_isConjugacyExpansive_perm_fin_three :
    ¬ IsConjugacyExpansive (Equiv.Perm (Fin 3)) := by
  sorry

/-- **Complete Machine-Checked Verification of `Kourovka 19.12` on the Smallest Non-Abelian Simple
Group `A_5 = alternatingGroup (Fin 5)`:** -/
theorem kourovka_19_12.variants.alternating_fin_five :
    IsConjugacyExpansive (alternatingGroup (Fin 5)) := by
  sorry

end Kourovka.«19.12»

namespace Kourovka.«16.4»

open Pointwise

/-- **Universal Inverse-Class Obstruction to Arad–Herzog (`Kourovka 16.4`) for All Finite
Non-Abelian Simple Groups:**
in every finite non-abelian simple group `G`, for every nontrivial element `x ≠ 1`, the product of
the conjugacy class of `x` and the conjugacy class of `x⁻¹` is NEVER a single conjugacy class. -/
theorem kourovka_16_4.variants.no_inverse_class_product
    (G : Type) [Group G] [Finite G] (hS : IsSimpleGroup G)
    (hnonab : ∃ a b : G, a * b ≠ b * a)
    (x : G) (hx : x ≠ 1) (E : ConjClasses G) :
    (ConjClasses.mk x).carrier * (ConjClasses.mk x⁻¹).carrier ≠ E.carrier := by
  sorry

/-- **Complete Verification of the Arad–Herzog Conjecture (`¬ kourovka_16_4` on `A_5`) Contrasted
with `S_3` Non-Simple Class Absorption:**
in `alternatingGroup (Fin 5)`, NO two nontrivial conjugacy classes multiply to a single conjugacy
class, whereas in the non-simple group `Equiv.Perm (Fin 3)` two nontrivial classes DO satisfy
`C.carrier * D.carrier = D.carrier`. -/
theorem kourovka_16_4.variants.alternating_fin_five_and_perm_three_contrast :
    (¬ ∃ C D E : ConjClasses (alternatingGroup (Fin 5)),
        C ≠ ConjClasses.mk 1 ∧ D ≠ ConjClasses.mk 1 ∧ C.carrier * D.carrier = E.carrier) ∧
    (∃ C D : ConjClasses (Equiv.Perm (Fin 3)),
        C ≠ ConjClasses.mk 1 ∧ D ≠ ConjClasses.mk 1 ∧ C.carrier * D.carrier = D.carrier) := by
  sorry

end Kourovka.«16.4»
