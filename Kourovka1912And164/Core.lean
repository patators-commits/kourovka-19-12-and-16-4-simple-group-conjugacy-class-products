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

def IsConjugacyExpansive (G : Type*) [Group G] : Prop :=
  ∀ N : Set G, (∀ g x : G, x ∈ N → g * x * g⁻¹ ∈ N) → ∀ C : ConjClasses G,
    Nat.card {D : ConjClasses G // D.carrier ⊆ N} ≤
      Nat.card {D : ConjClasses G // D.carrier ⊆ N * C.carrier}

section
variable {G : Type*} [Group G]

theorem classRep (C : ConjClasses G) : ∃ x : G, ConjClasses.mk x = C := by
  exact Quotient.exists_rep C

theorem orbitEq (x y : G) :
    ConjClasses.mk y = ConjClasses.mk x ↔ ∃ g : G, g * x * g⁻¹ = y := by
  have h : ConjClasses.mk x = ConjClasses.mk y ↔ IsConj x y := Quotient.eq
  rw [eq_comm, h]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(g : G), mul_inv_eq_iff_eq_mul.mpr hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩,
      show g * x = y * g from mul_inv_eq_iff_eq_mul.mp hg⟩

theorem memClass (x : G) (C : ConjClasses G) :
    x ∈ C.carrier ↔ ConjClasses.mk x = C := by
  obtain ⟨a, rfl⟩ := classRep C
  have h : ConjClasses.mk a = ConjClasses.mk x ↔ IsConj a x :=
    Quotient.eq
  have h' : ConjClasses.mk x = ConjClasses.mk a ↔ IsConj x a :=
    Quotient.eq
  first
  | exact h.symm.trans eq_comm
  | exact h'.symm

theorem classSubEq {C D : ConjClasses G} (h : C.carrier ⊆ D.carrier) : C = D := by
  obtain ⟨x, rfl⟩ := classRep C
  exact (memClass x D).mp (h ((memClass x _).mpr rfl))

theorem conjClass (g x : G) :
    ConjClasses.mk (g * x * g⁻¹) = ConjClasses.mk x :=
  (orbitEq x _).mpr ⟨g, rfl⟩

theorem conjMul (g x y : G) :
    g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by
  simp [mul_assoc]

theorem classOne {x : G} (h : ConjClasses.mk x = ConjClasses.mk 1) : x = 1 := by
  obtain ⟨g, rfl⟩ := (orbitEq 1 x).mp h
  simp

theorem productClass {a b : G} {C D : ConjClasses G}
    (ha : ConjClasses.mk a = C) (hb : ConjClasses.mk b = D) :
    (ConjClasses.mk (a * b)).carrier ⊆ C.carrier * D.carrier := by
  intro x hx
  obtain ⟨g, rfl⟩ := (orbitEq (a * b) x).mp ((memClass x _).mp hx)
  exact ⟨g * a * g⁻¹, (memClass _ _).mpr ((conjClass g a).trans ha),
    g * b * g⁻¹, (memClass _ _).mpr ((conjClass g b).trans hb),
    (conjMul g a b).symm⟩
end

theorem isConjugacyExpansive_of_class_injection
    (G : Type*) [Group G] [Finite G]
    (hπ : ∀ C : ConjClasses G, ∃ π : ConjClasses G → ConjClasses G,
      Function.Injective π ∧ ∀ D : ConjClasses G, (π D).carrier ⊆ D.carrier * C.carrier) :
    IsConjugacyExpansive G := by
  classical
  letI : Finite (ConjClasses G) :=
    Finite.of_surjective (ConjClasses.mk : G → ConjClasses G) classRep
  intro N _ C
  obtain ⟨π, hi, hp⟩ := hπ C
  let F : {D : ConjClasses G // D.carrier ⊆ N} →
      {D : ConjClasses G // D.carrier ⊆ N * C.carrier} :=
    fun D => ⟨π D.val, fun _ hx => by
      obtain ⟨a, ha, b, hb, he⟩ := hp D.val hx
      exact ⟨a, D.property ha, b, hb, he⟩⟩
  exact Nat.card_le_card_of_injective F
    (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))

section
variable {G : Type*} [Group G]

theorem centralShift [Finite G] (z : G) (hz : z ∈ Subgroup.center G) :
    ∃ e : Equiv.Perm (ConjClasses G), ∀ (N : Set G) (D : ConjClasses G),
      (e D).carrier ⊆ N * (ConjClasses.mk z).carrier ↔ D.carrier ⊆ N := by
  classical
  let r (D : ConjClasses G) := Classical.choose (classRep D)
  have hr (D : ConjClasses G) : ConjClasses.mk (r D) = D :=
    Classical.choose_spec (classRep D)
  let f (w : G) (D : ConjClasses G) := ConjClasses.mk (r D * w)
  have fixc (w : G) (hw : w ∈ Subgroup.center G) (g : G) :
      g * w * g⁻¹ = w := by
    rw [Subgroup.mem_center_iff.mp hw g]
    simp [mul_assoc]
  have hf (w : G) (hw : w ∈ Subgroup.center G) (x : G) :
      f w (ConjClasses.mk x) = ConjClasses.mk (x * w) := by
    obtain ⟨g, hg⟩ := (orbitEq x _).mp (hr (ConjClasses.mk x))
    exact (orbitEq (x * w) _).mpr ⟨g, by rw [conjMul, hg, fixc w hw]⟩
  have hi := (Subgroup.center G).inv_mem hz
  let e : Equiv.Perm (ConjClasses G) :=
    { toFun := f z
      invFun := f z⁻¹
      left_inv := by
        intro D
        obtain ⟨x, rfl⟩ := classRep D
        rw [hf z hz, hf z⁻¹ hi, mul_inv_cancel_right]
      right_inv := by
        intro D
        obtain ⟨x, rfl⟩ := classRep D
        rw [hf z⁻¹ hi, hf z hz, inv_mul_cancel_right] }
  refine ⟨e, ?_⟩
  intro N D
  change (f z D).carrier ⊆ _ ↔ _
  constructor
  · intro h x hx
    have hx' := (memClass x D).mp hx
    have hm : x * z ∈ (f z D).carrier := by
      apply (memClass _ _).mpr
      rw [← hx', hf z hz]
    obtain ⟨a, ha, b, hb, he⟩ := h hm
    obtain ⟨g, hg⟩ := (orbitEq z b).mp ((memClass b _).mp hb)
    have hb' : b = z := hg.symm.trans (fixc z hz g)
    rw [hb'] at he
    exact (mul_right_cancel he : a = x) ▸ ha
  · intro h
    obtain ⟨x, rfl⟩ := classRep D
    rw [hf z hz]
    intro y hy
    obtain ⟨a, ha, b, hb, he⟩ :=
      productClass (a := x) (b := z) rfl rfl hy
    exact ⟨a, h ha, b, hb, he⟩
end

theorem kourovka_19_12.variants.abelian
    (G : Type) [Group G] [Finite G] (hcomm : ∀ x y : G, x * y = y * x) :
    IsConjugacyExpansive G := by
  apply isConjugacyExpansive_of_class_injection G
  intro C
  obtain ⟨z, rfl⟩ := classRep C
  obtain ⟨e, he⟩ := centralShift z (Subgroup.mem_center_iff.mpr fun g => hcomm g z)
  exact ⟨e, e.injective, fun D => (he D.carrier D).mpr (Set.Subset.rfl)⟩

theorem card_classes_mul_center_eq
    (G : Type*) [Group G] [Finite G] (N : Set G)
    (hN : ∀ g x : G, x ∈ N → g * x * g⁻¹ ∈ N)
    (z : G) (hz : z ∈ Subgroup.center G) :
    Nat.card {D : ConjClasses G // D.carrier ⊆ N} =
      Nat.card {D : ConjClasses G // D.carrier ⊆ N * (ConjClasses.mk z).carrier} := by
  obtain ⟨e, he⟩ := centralShift z hz
  exact Nat.card_congr (e.subtypeEquiv (fun D => (he N D).symm))

section
variable {G : Type*} [Group G]

theorem absorption_obstruction [Finite G] (C D : ConjClasses G)
    (hc : C ≠ ConjClasses.mk 1) (hm : C.carrier * D.carrier = D.carrier) :
    ¬ IsConjugacyExpansive G := by
  classical
  letI : Finite (ConjClasses G) :=
    Finite.of_surjective (ConjClasses.mk : G → ConjClasses G) classRep
  let N : Set G := {x | ConjClasses.mk x = C ∨ ConjClasses.mk x = ConjClasses.mk 1}
  have hn : ∀ g x : G, x ∈ N → g * x * g⁻¹ ∈ N := by
    intro g x hx
    change ConjClasses.mk (g * x * g⁻¹) = C ∨
      ConjClasses.mk (g * x * g⁻¹) = ConjClasses.mk 1
    rw [conjClass]
    exact hx
  have sub : N * D.carrier ⊆ D.carrier := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases ha with ha | ha
    · rw [← hm]
      exact ⟨a, (memClass _ _).mpr ha, b, hb, rfl⟩
    · change a * b ∈ D.carrier
      rw [classOne ha, one_mul]
      exact hb
  let X := {E : ConjClasses G // E.carrier ⊆ N}
  let Y := {E : ConjClasses G // E.carrier ⊆ N * D.carrier}
  let f : Bool → X
    | false => ⟨C, fun x hx => Or.inl ((memClass x C).mp hx)⟩
    | true => ⟨ConjClasses.mk 1, fun x hx => Or.inr ((memClass x _).mp hx)⟩
  have hf : Function.Injective f := by
    rintro (_ | _) (_ | _) h
    · rfl
    · exact (hc (congrArg Subtype.val h)).elim
    · exact (hc (congrArg Subtype.val h).symm).elim
    · rfl
  have hg : Function.Injective (fun _ : Y => ()) := by
    intro a b _
    exact Subtype.ext ((classSubEq (Set.Subset.trans a.property sub)).trans
      (classSubEq (Set.Subset.trans b.property sub)).symm)
  intro h
  have bad : Nat.card Bool ≤ Nat.card Unit :=
    (Nat.card_le_card_of_injective f hf).trans
      ((h N hn D).trans (Nat.card_le_card_of_injective _ hg))
  simp [Nat.card_eq_fintype_card] at bad
end

private theorem onto_of_card {α β : Type} [Fintype α] [Fintype β]
    (f : α → β) (hi : Function.Injective f)
    (hc : Fintype.card β ≤ Fintype.card α) : Function.Surjective f := by
  exact ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, Nat.le_antisymm (Fintype.card_le_of_injective f hi) hc⟩).2

namespace Three

abbrev P := Equiv.Perm (Fin 3)

def t : P := Equiv.swap 0 1
def r : P := t * Equiv.swap 1 2

def elem (i : Fin 6) : P :=
  match i.val with
  | 0 => 1
  | 1 => t
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 2
  | 4 => r
  | _ => r⁻¹

def orbit (i : Fin 6) (x : P) := elem i * x * (elem i)⁻¹

theorem onto : Function.Surjective elem := by
  apply onto_of_card
  · have h : ∀ i j : Fin 6, (∀ a : Fin 3, elem i a = elem j a) → i = j := by
      decide +kernel
    exact fun i j he => h i j (fun a => congrArg (fun p : P => p a) he)
  · rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    decide

theorem table : ∀ i j : Fin 6, ∃ k : Fin 6,
    ∀ a : Fin 3, (orbit i r * orbit j t) a = orbit k t a := by
  decide +kernel

theorem hit : ∃ j : Fin 6, ∀ a : Fin 3, (r * orbit j t) a = t a := by
  decide +kernel

end Three

theorem threeCertificate :
    ∃ C D : ConjClasses (Equiv.Perm (Fin 3)),
      C ≠ ConjClasses.mk 1 ∧ D ≠ ConjClasses.mk 1 ∧ C.carrier * D.carrier = D.carrier := by
  refine ⟨ConjClasses.mk Three.r, ConjClasses.mk Three.t, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun p : Three.P => p 0) (classOne h)
    exact (show Three.r 0 ≠ (1 : Three.P) 0 by decide) he
  · intro h
    have he := congrArg (fun p : Three.P => p 0) (classOne h)
    exact (show Three.t 0 ≠ (1 : Three.P) 0 by decide) he
  · apply Set.Subset.antisymm
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨g, rfl⟩ := (orbitEq Three.r a).mp ((memClass _ _).mp ha)
      obtain ⟨h, rfl⟩ := (orbitEq Three.t b).mp ((memClass _ _).mp hb)
      obtain ⟨i, rfl⟩ := Three.onto g
      obtain ⟨j, rfl⟩ := Three.onto h
      obtain ⟨k, hk⟩ := Three.table i j
      apply (memClass _ _).mpr
      exact (orbitEq Three.t _).mpr ⟨Three.elem k, (Equiv.ext hk).symm⟩
    · obtain ⟨j, hj⟩ := Three.hit
      have he : Three.r * Three.orbit j Three.t = Three.t := Equiv.ext hj
      have hs := productClass (a := Three.r) (b := Three.orbit j Three.t)
        rfl (conjClass (Three.elem j) Three.t)
      rw [he] at hs
      exact hs

theorem not_isConjugacyExpansive_perm_fin_three :
    ¬ IsConjugacyExpansive (Equiv.Perm (Fin 3)) := by
  obtain ⟨C, D, hc, _, hm⟩ := threeCertificate
  exact absorption_obstruction C D hc hm

def matching5 (i : Fin 5) : Equiv.Perm (Fin 5) :=
  (Equiv.swap 0 i).trans (if i = 1 then Equiv.swap 3 4 else Equiv.refl _)

namespace Five

abbrev A := alternatingGroup (Fin 5)
abbrev P := Equiv.Perm (Fin 5)

def pair (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d) : A :=
  ⟨Equiv.swap a b * Equiv.swap c d, by
    change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1
    rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
    simp⟩

def u : A := pair 0 1 1 2 (by decide) (by decide)
def t : A := u * pair 2 3 3 4 (by decide) (by decide)

def v (n : Nat) : A :=
  match n with
  | 0 => 1
  | 1 => pair 0 1 2 3 (by decide) (by decide)
  | 2 => pair 0 2 1 3 (by decide) (by decide)
  | _ => pair 0 3 1 2 (by decide) (by decide)

def rep (i : Fin 5) : A :=
  match i.val with
  | 0 => 1
  | 1 => v 1
  | 2 => u
  | 3 => t
  | _ => t * t

def tag (n : Nat) : Fin 5 :=
  if n = 0 then 0 else if n < 16 then 1 else if n < 36 then 2
  else if n < 48 then 3 else 4

def conjugator (n : Nat) : A :=
  if n = 0 then 1
  else if n < 16 then t ^ ((n - 1) / 3) * u ^ ((n - 1) % 3)
  else if n < 36 then t ^ ((n - 16) / 4) * v ((n - 16) % 4)
  else u ^ ((n % 12) / 4) * v (n % 4)

def entry (n : Nat) : A :=
  conjugator n * rep (tag n) * (conjugator n)⁻¹

def code (x : A) : Nat :=
  (x.val 0).val + 5 * ((x.val 1).val + 5 * ((x.val 2).val +
    5 * ((x.val 3).val + 5 * (x.val 4).val)))

def keys : List Nat := (List.range 60).map (fun n => code (entry n))

def position (x : A) : Nat := keys.idxOf (code x)

def label (x : A) : Fin 5 := tag (position x)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem index_check : ∀ n : Fin 60, position (entry n.val) = n.val := by
  decide +kernel

theorem label_check : ∀ i : Fin 5, label (rep i) = i := by
  decide +kernel

theorem orbit_check : ∀ n : Fin 60, ∀ i : Fin 5,
    label (entry n.val * rep i * (entry n.val)⁻¹) = i := by
  decide +kernel

theorem matching_check : ∀ i j : Fin 5, ∃ n : Fin 60,
    tag n.val = i ∧ label (rep j * entry n.val) = matching5 i j := by
  decide +kernel

theorem second_check : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → ∃ n : Fin 60,
    tag n.val = i ∧ label (rep j * entry n.val) ≠ matching5 i j := by
  decide +kernel

theorem onto : Function.Surjective (fun n : Fin 60 => entry n.val) := by
  classical
  apply onto_of_card
  · intro i j h
    apply Fin.ext
    exact (index_check i).symm.trans
      ((congrArg position h).trans (index_check j))
  · let s : P := Equiv.swap 0 1
    have hs : s ∉ alternatingGroup (Fin 5) := by
      change Equiv.Perm.sign (Equiv.swap (0 : Fin 5) 1) ≠ 1
      rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]
      decide
    have odd (x : A) : s * x.val ∉ alternatingGroup (Fin 5) := by
      intro h
      apply hs
      simpa [mul_assoc] using (alternatingGroup (Fin 5)).mul_mem h
        ((alternatingGroup (Fin 5)).inv_mem x.property)
    let f : Bool × A → P := fun p => if p.1 then s * p.2.val else p.2.val
    have hf : Function.Injective f := by
      rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ h
      · change x.val = y.val at h
        exact congrArg (fun a : A => (false, a)) (Subtype.ext h)
      · change x.val = s * y.val at h
        exact (odd y (h ▸ x.property)).elim
      · change s * x.val = y.val at h
        exact (odd x (h.symm ▸ y.property)).elim
      · change s * x.val = s * y.val at h
        exact congrArg (fun a : A => (true, a)) (Subtype.ext (mul_left_cancel h))
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_perm,
      Fintype.card_fin] at hc
    rw [Fintype.card_fin]
    have hc' : 2 * Fintype.card A ≤ 120 := by
      rw [show Nat.factorial 5 = 120 by decide] at hc
      exact hc
    omega

def cls (i : Fin 5) : ConjClasses A := ConjClasses.mk (rep i)

theorem classify (x : A) : cls (label x) = ConjClasses.mk x := by
  obtain ⟨n, hn⟩ := onto x
  change entry n.val = x at hn
  subst x
  unfold label
  rw [index_check n]
  exact (conjClass (conjugator n.val) (rep (tag n.val))).symm

theorem bij : Function.Bijective cls := by
  constructor
  · intro i j h
    obtain ⟨g, hg⟩ := (orbitEq (rep j) (rep i)).mp h
    obtain ⟨n, hn⟩ := onto g
    change entry n.val = g at hn
    subst g
    exact (label_check i).symm.trans
      ((congrArg label hg.symm).trans (orbit_check n j))
  · intro C
    obtain ⟨x, rfl⟩ := classRep C
    exact ⟨label x, classify x⟩

theorem edge (i j : Fin 5) (n : Fin 60) (hn : tag n.val = i) :
    (cls (label (rep j * entry n.val))).carrier ⊆
      (cls j).carrier * (cls i).carrier := by
  rw [classify]
  apply productClass rfl
  rw [← hn]
  exact conjClass (conjugator n.val) (rep (tag n.val))

end Five

theorem fiveCertificate :
    ∃ e : Fin 5 ≃ ConjClasses (alternatingGroup (Fin 5)),
      e 0 = ConjClasses.mk 1 ∧ ∀ i j : Fin 5,
        (e (matching5 i j)).carrier ⊆ (e j).carrier * (e i).carrier ∧
        (i ≠ 0 → j ≠ 0 → ∃ k : Fin 5, k ≠ matching5 i j ∧
          (e k).carrier ⊆ (e j).carrier * (e i).carrier) := by
  let e := Equiv.ofBijective Five.cls Five.bij
  refine ⟨e, rfl, ?_⟩
  intro i j
  constructor
  · obtain ⟨n, hn, he⟩ := Five.matching_check i j
    rw [← he]
    exact Five.edge i j n hn
  · intro hi hj
    obtain ⟨n, hn, he⟩ := Five.second_check i j hi hj
    exact ⟨_, he, Five.edge i j n hn⟩

theorem kourovka_19_12.variants.alternating_fin_five :
    IsConjugacyExpansive (alternatingGroup (Fin 5)) := by
  obtain ⟨e, _, ht⟩ := fiveCertificate
  apply isConjugacyExpansive_of_class_injection
  intro C
  obtain ⟨i, rfl⟩ := e.surjective C
  let p := (e.symm.trans (matching5 i)).trans e
  refine ⟨p, p.injective, ?_⟩
  intro D
  obtain ⟨j, rfl⟩ := e.surjective D
  change (e (matching5 i (e.symm (e j)))).carrier ⊆ _
  rw [e.symm_apply_apply]
  exact (ht i j).1

end Kourovka.«19.12»

namespace Kourovka.«16.4»

open Pointwise
open Kourovka.«19.12»

theorem kourovka_16_4.variants.no_inverse_class_product
    (G : Type) [Group G] [Finite G] (hS : IsSimpleGroup G)
    (hnonab : ∃ a b : G, a * b ≠ b * a)
    (x : G) (hx : x ≠ 1) (E : ConjClasses G) :
    (ConjClasses.mk x).carrier * (ConjClasses.mk x⁻¹).carrier ≠ E.carrier := by
  intro h
  have he : (1 : G) ∈ E.carrier := by
    rw [← h]
    exact ⟨x, (memClass _ _).mpr rfl, x⁻¹, (memClass _ _).mpr rfl,
      mul_inv_cancel x⟩
  have he' := (memClass 1 E).mp he
  have hc : x ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have hm : g * x * g⁻¹ * x⁻¹ ∈ E.carrier := by
      rw [← h]
      exact ⟨g * x * g⁻¹, (memClass _ _).mpr (conjClass g x),
        x⁻¹, (memClass _ _).mpr rfl, rfl⟩
    have hu := classOne (((memClass _ _).mp hm).trans he'.symm)
    have ht : g * x * g⁻¹ = x := by
      simpa [mul_assoc] using congrArg (fun a : G => a * x) hu
    exact mul_inv_eq_iff_eq_mul.mp ht
  have hn : (Subgroup.center G).Normal := inferInstance
  have hs : Subgroup.center G = ⊥ ∨ Subgroup.center G = ⊤ := by
    first
    | exact hS.eq_bot_or_eq_top_of_normal _ hn
    | exact hn.eq_bot_or_eq_top
    | exact IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hn
  rcases hs with hb | ht
  · rw [hb] at hc
    exact hx (Subgroup.mem_bot.mp hc)
  · obtain ⟨a, b, hab⟩ := hnonab
    have hb : b ∈ Subgroup.center G := by rw [ht]; exact Subgroup.mem_top _
    exact hab (Subgroup.mem_center_iff.mp hb a)

theorem kourovka_16_4.variants.alternating_fin_five_and_perm_three_contrast :
    (¬ ∃ C D E : ConjClasses (alternatingGroup (Fin 5)),
        C ≠ ConjClasses.mk 1 ∧ D ≠ ConjClasses.mk 1 ∧ C.carrier * D.carrier = E.carrier) ∧
    (∃ C D : ConjClasses (Equiv.Perm (Fin 3)),
        C ≠ ConjClasses.mk 1 ∧ D ≠ ConjClasses.mk 1 ∧ C.carrier * D.carrier = D.carrier) := by
  refine ⟨?_, threeCertificate⟩
  rintro ⟨C, D, E, hc, hd, hm⟩
  obtain ⟨e, h0, ht⟩ := fiveCertificate
  obtain ⟨j, rfl⟩ := e.surjective C
  obtain ⟨i, rfl⟩ := e.surjective D
  obtain ⟨k, hk, hsub⟩ := (ht i j).2 (fun h => hd ((congrArg e h).trans h0))
    (fun h => hc ((congrArg e h).trans h0))
  have hsub' := (ht i j).1
  rw [hm] at hsub hsub'
  exact hk (e.injective ((classSubEq hsub).trans (classSubEq hsub').symm))

end Kourovka.«16.4»
