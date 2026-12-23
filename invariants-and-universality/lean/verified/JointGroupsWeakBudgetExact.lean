module
public import JointGroupsWeakGroupExact
public import JointGroupsUpperBudgetExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem weakTableCover_finite_single {I : Type u} (J : ExceptionIdeal I)
    {a b : I → Cardinal.{u}} (hb : ∀ i, ℵ₀ ≤ b i) {q : Cardinal.{u}} (hq : q < ℵ₀) :
    WeakTableCover J a b q → WeakTableCover J a b 1 := by
  let (i : I) : Inhabited (b i).ord.ToType := ⟨zeroOrdinalSlot (hb i)⟩
  apply cofinalAt_finite_single q hq (fun _ => ⟨∅,∅,fun x _ => False.elim x.property⟩)
    (fun S T i => sumTable (hb i) (S i) (T i))
  · intro A S T h
    apply outside_mono J ?_ h
    intro i h
    obtain ⟨f,g,p,h⟩ := h
    obtain ⟨f',g',h'⟩ := sumTable_left (hb i) (S i) (T i)
    exact ⟨f.trans f',g.trans g',p,fun x y => (h' _ _).trans (h x y)⟩
  · intro A S T h
    apply outside_mono J ?_ h
    intro i h
    obtain ⟨f,g,p,h⟩ := h
    obtain ⟨f',g',h'⟩ := sumTable_right (hb i) (S i) (T i)
    exact ⟨f.trans f',g.trans g',p,fun x y => (h' _ _).trans (h x y)⟩

theorem classTwo_fits_smallDivisible {a k : Cardinal.{u}} (h : a ≤ k) (G : ClassTwoCode a) :
    G.val.derivedFits (Multiplicative (SmallDivisible k)) := by
  let : Group G.val.verts := G.val.group
  let : CommGroup (commutator G.val.verts) := derivedCommGroup G.property
  have hK : Cardinal.mk (Additive (commutator G.val.verts)) ≤ k :=
    (Cardinal.mk_subtype_le _).trans ((guest_size_of_boundedCode G.val).trans h)
  obtain ⟨v,hv⟩ := embeds_small_divisible (Additive (commutator G.val.verts)) hK
  exact ⟨v.toMultiplicative,hv⟩

theorem allCover_fits_smallDivisible {I : Type u} (J : ExceptionIdeal I)
    {a b : I → Cardinal.{u}} {k : Cardinal.{u}} (ha : ∀ i, a i ≤ k) (hb : ∀ i, b i ≤ k)
    (q : Cardinal.{u}) :
    AllClassTwoCover J a b q ↔ groupCoverInternal J (Multiplicative (SmallDivisible k)) a b q := by
  constructor
  · unfold AllClassTwoCover groupCoverInternal
    apply joint_cover_of_coding J
      (fun i (G : DerivedCode (Multiplicative (SmallDivisible k)) (a i)) => G.val)
      (fun i (H : ClassTwoCode (b i)) => (⟨H,classTwo_fits_smallDivisible (hb i) H⟩ :
        DerivedCode (Multiplicative (SmallDivisible k)) (b i)))
    exact fun _ _ _ h => h
  · unfold AllClassTwoCover groupCoverInternal
    apply joint_cover_of_coding J
      (fun i (G : ClassTwoCode (a i)) => (⟨G,classTwo_fits_smallDivisible (ha i) G⟩ :
        DerivedCode (Multiplicative (SmallDivisible k)) (a i)))
      (fun i (H : DerivedCode (Multiplicative (SmallDivisible k)) (b i)) => H.val)
    exact fun _ _ _ h => h

theorem all_groups_upper_from_weak {I : Type u} (J : ExceptionIdeal I)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hab : ∀ i, a i ≤ b i)
    {w m : Cardinal.{u}} (hW : WeakTableCover J a b w)
    (hM : SetCover J (fun i => ((b i) ^ (ℵ₀ : Cardinal.{u})).ord.ToType) a b m) :
    AllClassTwoCover J a b (max w m) := by
  let c (i : I) := b i ^ (ℵ₀ : Cardinal.{u})
  let K := ⨆ i, c i
  have hc (i : I) : c i ≤ K := le_ciSup Cardinal.bddAbove_of_small i
  have hbK (i : I) : b i ≤ K := (le_countable_power (b i)).trans (hc i)
  have haK (i : I) : a i ≤ K := (hab i).trans (hbK i)
  let C := Multiplicative (SmallDivisible K)
  choose ask hAsk using fun i (G : ClassTwoCode (a i)) =>
    weak_request_receiving_group (ha i) (hb i) (hab i) G
  have makeTemp (r : Cardinal.{u}) : WeakTableCover J a b r → AllClassTwoCover J a c r :=
    joint_cover_of_coding J ask (fun i H => weakReceiverCode (hb i) H) hAsk r
  have trim (r : Cardinal.{u}) (hr : r*r ≤ r) (hW : WeakTableCover J a b r)
      (hM : SetCover J (fun i => (c i).ord.ToType) a b r) : AllClassTwoCover J a b r :=
    (allCover_fits_smallDivisible J haK hbK r).mpr
      (groupCoverInternal_trim J hb hr ((allCover_fits_smallDivisible J haK hc r).mp (makeTemp r hW)) hM)
  let q := max w m
  by_cases hq : ℵ₀ ≤ q
  · exact trim q (Cardinal.mul_eq_self hq).le (cofinalAt_budget_mono (le_max_left _ _) hW)
      (cofinalAt_budget_mono (le_max_right _ _) hM)
  · have hq' : q < ℵ₀ := lt_of_not_ge hq
    have hw₁ := weakTableCover_finite_single J hb ((le_max_left w m).trans_lt hq') hW
    have hm₁ := setCover_finite_single J (fun i => (c i).ord.ToType) hb
      ((le_max_right w m).trans_lt hq') hM
    have h1 : 1 ≤ q := (cofinalAt_one_le (fun i =>
      (⟨∅,∅,fun x _ => False.elim x.property⟩ : TableCode (a i).ord.ToType (a i))) hW).trans
        (le_max_left _ _)
    exact cofinalAt_budget_mono h1 (trim 1 (by simp) hw₁ hm₁)

#print axioms all_groups_upper_from_weak
end
end IU.Root.Ch17.JointGroups
