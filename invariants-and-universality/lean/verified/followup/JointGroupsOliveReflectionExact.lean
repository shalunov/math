module
public import JointGroupsOliveClubExact

@[expose] public section
open scoped Classical Cardinal
open Order Ordinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def IntervalRealizes {X Y : Type u} [LinearOrder X] (phi : Bool → Y → Y → Prop)
    (psi : Y → Y → Y → Prop) (f : X → X → Bool) (a : X → Y) : Prop :=
  (∀ ⦃i j⦄, i < j → phi (f i j) (a i) (a j)) ∧
  (∀ ⦃i j k⦄, i < j → j < k → (∀ t ∈ Set.Icc i j, f t k = false) →
    psi (a i) (a j) (a k))

def IntervalExclusion {Y : Type u} (phi : Bool → Y → Y → Prop)
    (psi : Y → Y → Y → Prop) : Prop :=
  ∀ a b c d, phi false a b → phi true b c → phi true b d → psi a c d → False

def intervalBitTable {X B : Type u} [LinearOrder X] [LinearOrder B] [SuccOrder B]
    (k : X → X) (L : X → B → X) (s : B → Bool) (a b : X) : Bool :=
  if h : ∃ p : X × B, b = k p.1 ∧ a ∈ Set.Ioc (L p.1 p.2) (L p.1 (Order.succ p.2)) then
    s h.choose.2 else false

theorem intervalBitTable_on {X B : Type u} [LinearOrder X] [LinearOrder B] [SuccOrder B]
    (k : X → X) (hk : Function.Injective k) (L : X → B → X) (hL : ∀ j, StrictMono (L j))
    (s : B → Bool) (a j : X) (ξ : B) (ha : a ∈ Set.Ioc (L j ξ) (L j (Order.succ ξ))) :
    intervalBitTable k L s a (k j) = s ξ := by
  have h : ∃ p : X × B, k j = k p.1 ∧ a ∈ Set.Ioc (L p.1 p.2) (L p.1 (Order.succ p.2)) :=
    ⟨(j,ξ), rfl,ha⟩
  rw [intervalBitTable,dite_eq_left h]
  have he : h.choose.1 = j := hk h.choose_spec.1.symm
  have hm : a ∈ Set.Ioc (L j h.choose.2) (L j (Order.succ h.choose.2)) := by
    have hh := h.choose_spec.2
    have hh₁ := congrArg (fun x => L x h.choose.2) he
    have hh₂ := congrArg (fun x => L x (Order.succ h.choose.2)) he
    rw [hh₁,hh₂] at hh
    exact hh
  apply congrArg s
  rcases lt_trichotomy h.choose.2 ξ with hl | hh | hr
  · exact False.elim ((ha.1.trans_le hm.2).not_ge ((hL _).monotone (Order.succ_le_of_lt hl)))
  · exact hh
  · exact False.elim ((hm.1.trans_le ha.2).not_ge ((hL _).monotone (Order.succ_le_of_lt hr)))

def intervalLeast {X Y : Type u} [LinearOrder X] [WellFoundedLT X] (addr : Y ↪ X)
    (phi : Bool → Y → Y → Prop) (a : X → Y) (e : Bool) (v i : X) : X :=
  let W := {j | i < j ∧ ∃ z : Y, addr z = v ∧ phi e z (a j)}
  if h : W.Nonempty then WellFoundedLT.min W h else i

theorem intervalLeast_spec {X Y : Type u} [LinearOrder X] [WellFoundedLT X] (addr : Y ↪ X)
    (phi : Bool → Y → Y → Prop) (a : X → Y) (e : Bool) (z : Y) (i k : X)
    (hi : i < k) (hk : phi e z (a k)) :
    i < intervalLeast addr phi a e (addr z) i ∧ phi e z (a (intervalLeast addr phi a e (addr z) i)) := by
  let W := {j | i < j ∧ ∃ y : Y, addr y = addr z ∧ phi e y (a j)}
  have h : W.Nonempty := ⟨k, hi, z, rfl, hk⟩
  have hm := wellFounded_lt.min_mem W h
  obtain ⟨hm',w,hz,hw⟩ := hm
  have e' := addr.injective hz
  subst w
  change i < (if h : W.Nonempty then WellFoundedLT.min W h else i) ∧
    phi e z (a (if h : W.Nonempty then WellFoundedLT.min W h else i))
  rw [dite_eq_left h]
  exact ⟨hm',hw⟩

theorem intervalReflectionClub {c : Cardinal.{u}} {Y : Type u} (hc : c.IsRegular) (hn : ℵ₀ < c)
    (addr : Y ↪ IntervalOrdinal c) (phi : Bool → Y → Y → Prop) (a : IntervalOrdinal c → Y) :
    ∃ E : Set (IntervalOrdinal c), IsClub E ∧
      (∀ γ ∈ E, ∀ i < γ, addr (a i) < γ) ∧
      (∀ γ ∈ E, ∀ (z : Y) (i k : IntervalOrdinal c) (e : Bool), addr z < γ → i < γ →
         i < k → phi e z (a k) → ∃ j, i < j ∧ j < γ ∧ phi e z (a j)) := by
  let ff y i := max (addr (a y)) (max (intervalLeast addr phi a false y i)
    (intervalLeast addr phi a true y i))
  let E := {γ | ∀ y < γ, ∀ i < γ, ff y i < γ}
  refine ⟨E,intervalTwoVariableClosure_isClub hc hn ff,?_ ,?_⟩
  · intro γ hg i hi
    exact (le_max_left _ _).trans_lt (hg i hi i hi)
  · intro γ hg z i k e hz hi hik hp
    have he := intervalLeast_spec addr phi a e z i k hik hp
    have ht : intervalLeast addr phi a e (addr z) i ≤ ff (addr z) i := by
      cases e
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨_,he.1,ht.trans_lt (hg _ hz _ hi),he.2⟩

#print axioms intervalReflectionClub
end
end IU.Root.Ch17.JointGroups
