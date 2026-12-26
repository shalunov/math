import IUSigma1075
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Finite Følner averaging with multiplicities for actions with stabilizers. -/
namespace IU1075
open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {A X C : Type} [Group A]

def overlap (F : Finset A) (g : A) : Finset A := F.filter (fun a => a*g ∈ F)

/-- The right Følner criterion, using |F \ Fg⁻¹| / |F|. -/
def Amenable (A : Type) [Group A] : Prop :=
  ∀ E : Finset A, ∀ ε : ℝ, 0 < ε → ∃ F : Finset A, F.Nonempty ∧
    ∀ g ∈ E, (F.card : ℝ) - (overlap F g).card < ε * F.card

namespace CFW
variable [MulAction A X]

def coin (p : Prop) : ℝ := if p then 1 else 0

def bad (s : X → X) (g : A) (x : X) := coin (s x ≠ s (g • x))

def clash (F : Finset A) (c : X → C) (g : A) (x : X) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, c (a • x) = c (b • g • x) ∧ a • x ≠ b • g • x

def bucket (F : Finset A) (c : X → C) (x : X) (i : C) : Finset A :=
  F.filter fun a => c (a • x) = i

def hit (F : Finset A) (c : X → C) (z : C × ℕ) (x : X) : Prop :=
  z.2 < (bucket F c x z.1).card

def labels (F : Finset A) (C : Type) [Fintype C] : Finset (C × ℕ) :=
  univ ×ˢ range F.card

theorem mass [Fintype C] (c : X → C) (F B : Finset A) (h : B ⊆ F) (x : X) :
    ∑ z ∈ labels F C, coin (hit B c z x) = (B.card : ℝ) := by
  unfold labels
  rw [sum_product]
  calc
    _ = ∑ i : C, ∑ a ∈ B, (if c (a • x) = i then (1:ℝ) else 0) := by
      refine sum_congr rfl fun i _ => ?_
      have hc : (bucket B c x i).card ≤ F.card :=
        le_trans (card_filter_le _ _) (card_le_card h)
      have he : (range F.card).filter (fun k => k < (bucket B c x i).card) =
          range (bucket B c x i).card := by
        ext k
        simp only [mem_filter,mem_range]
        exact and_iff_right_of_imp fun hk => lt_of_lt_of_le hk hc
      have calcHit (k : ℕ) : coin (hit B c (i,k) x) =
          if k < (bucket B c x i).card then 1 else 0 := by
        by_cases h' : k < (bucket B c x i).card <;> simp [coin,hit,h']
      simp only [calcHit, sum_boole, he, card_range]
      rfl
    _ = _ := by rw [sum_comm]; simp

theorem common (F : Finset A) (c : X → C) (g : A) (x : X) (z : C × ℕ)
    (h : hit (overlap F g) c z (g • x)) : hit F c z x ∧ hit F c z (g • x) := by
  constructor
  · apply lt_of_lt_of_le h
    refine card_le_card_of_injOn (fun a => a*g) ?_ (fun _ _ _ _ e => mul_right_cancel e)
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, by rw [mul_smul]; exact he⟩
  · apply lt_of_lt_of_le h
    apply card_le_card
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,he⟩

def Patches (F : Finset A) (c : X → C) (s : X → X) (z : C × ℕ) (u : X → X) : Prop :=
  (∀ x, hit F c z x → ∃ a ∈ F, u x = a • x ∧ c (a • x) = z.1) ∧
  (∀ x, ¬ hit F c z x → u x = s x)

theorem local_bound (F : Finset A) (c : X → C) (s : X → X) (g : A) (x : X)
    (z : C × ℕ) {u : X → X} (hu : Patches F c s z u) :
    bad u g x + coin (hit F c z x) * bad s g x + 2 * coin (hit (overlap F g) c z (g • x))
      ≤ bad s g x + coin (hit F c z x) + coin (hit F c z (g • x)) +
        coin (hit F c z x) * coin (clash F c g x) := by
  have both := common F c g x z
  by_cases hx : hit F c z x
  · by_cases hy : hit F c z (g • x)
    · have h : u x = u (g • x) ∨ clash F c g x := by
        by_cases eq : u x = u (g • x)
        · exact Or.inl eq
        obtain ⟨a,ha,ea,ca⟩ := hu.1 x hx
        obtain ⟨b,hb,eb,cb⟩ := hu.1 _ hy
        exact Or.inr ⟨a,ha,b,hb,ca.trans cb.symm,by rwa [← ea,← eb]⟩
      have h1 : bad u g x ≤ coin (clash F c g x) := by
        rcases h with h|h
        · simp [bad,coin,h]; split <;> norm_num
        · simp [bad,coin,h]; split <;> norm_num
      have h2 : coin (hit (overlap F g) c z (g • x)) ≤ 1 := by unfold coin; split <;> norm_num
      simp only [show coin (hit F c z x) = 1 by simp [coin,hx],
        show coin (hit F c z (g • x)) = 1 by simp [coin,hy]]
      linarith
    · have ho := mt (fun h => (both h).2) hy
      simp only [coin,bad,hx,hy,ho,ite_true,ite_false]
      split_ifs <;> norm_num
  · have ho := mt (fun h => (both h).1) hx
    by_cases hy : hit F c z (g • x)
    · simp only [coin,bad,hx,hy,ho,ite_true,ite_false]
      split_ifs <;> norm_num
    · simp [coin,bad,hx,hy,ho,hu.2 x hx,hu.2 _ hy]
      split <;> norm_num

theorem patch_sum [Fintype C] (F : Finset A) (c : X → C) (s : X → X) (g : A)
    (u : C × ℕ → X → X) (h : ∀ z, Patches F c s z (u z)) (x : X) :
    (∑ z ∈ labels F C, bad (u z) g x) + (F.card : ℝ) * bad s g x ≤
      ((labels F C).card : ℝ) * bad s g x + 2 * ((F.card : ℝ) - (overlap F g).card)
        + F.card * coin (clash F c g x) := by
  have b := sum_le_sum (s := labels F C) (fun z _ => local_bound F c s g x z (h z))
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul,
    mass c F F (Subset.refl _) x, mass c F F (Subset.refl _) (g • x),
    mass c F (overlap F g) (filter_subset _ _) (g • x)] at b
  linarith

variable [MeasurableSpace X] [MeasurableConstSMul A X]

def Admissible (A : Type) [Group A] [MulAction A X] (s : X → X) : Prop :=
  Measurable s ∧ (∀ y, {x | s x = y}.Finite) ∧ ∀ x, s x ∈ MulAction.orbit A x

theorem patch [Countable A] [MeasurableSpace C] [MeasurableSingletonClass C]
    {F : Finset A} (hF : F.Nonempty) {c : X → C} (mc : Measurable c)
    {s : X → X} (ms : Admissible A s) (z : C × ℕ) :
    ∃ u, Admissible A u ∧ Patches F c s z u := by
  have mh : Measurable (hit F c z) := by
    have m : Measurable (fun x => (bucket F c x z.1).card) := by
      simp only [bucket,card_filter]
      exact F.measurable_sum fun a _ => Measurable.ite
        ((mc.comp (measurable_id.const_smul a)) (measurableSet_singleton z.1))
        measurable_const measurable_const
    exact (measurable_of_countable (fun k : ℕ => z.2 < k)).comp m
  have : Nonempty F := hF.to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat F
  let p := fun i x => hit F c z x → c ((e i).val • x) = z.1
  have ex : ∀ x, ∃ i, p i x := by
    intro x
    by_cases h : hit F c z x
    · obtain ⟨a,ha⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
      obtain ⟨i,hi⟩ := he ⟨a,(mem_filter.mp ha).1⟩
      exact ⟨i,fun _ => by rw [hi]; exact (mem_filter.mp ha).2⟩
    exact ⟨0,fun h' => (h h').elim⟩
  let v := fun x => (e (Nat.find (ex x))).val • x
  have mv : Measurable v := Measurable.find (f := fun i x => (e i).val • x) (p := p)
    (fun i => measurable_id.const_smul _) (fun i => (mh.imp
      (measurableSet_setOfPred.mp ((mc.comp (measurable_id.const_smul (e i).val))
        (measurableSet_singleton z.1)))).setOf) ex
  let u := fun x => if hit F c z x then v x else s x
  have hu : Patches F c s z u :=
    ⟨fun x h => ⟨_,(e (Nat.find (ex x))).property,ite_eq_left h,Nat.find_spec (ex x) h⟩,
      fun _ h => ite_eq_right h⟩
  refine ⟨u, ⟨Measurable.ite mh.setOf mv ms.1,?_,?_⟩,hu⟩
  · intro y
    apply ((ms.2.1 y).union (F.finite_toSet.image (fun a => a⁻¹ • y))).subset
    intro x hx
    change u x = y at hx
    by_cases h : hit F c z x
    · obtain ⟨a,ha,eu,_⟩ := hu.1 _ h
      exact Or.inr ⟨a,ha, by dsimp only; rw [← hx,eu,inv_smul_smul]⟩
    exact Or.inl ((hu.2 _ h).symm.trans hx)
  · intro x
    by_cases h : hit F c z x
    · obtain ⟨a,_,eu,_⟩ := hu.1 _ h
      exact MulAction.mem_orbit_iff.mpr ⟨a,eu.symm⟩
    rw [hu.2 _ h]
    exact ms.2.2 x

end CFW
end
end IU1075
