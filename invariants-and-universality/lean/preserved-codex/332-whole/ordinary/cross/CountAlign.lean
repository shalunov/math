import CountRanks

namespace InvariantsUniversality.CountArity.Dock.Ranked
open Set Function
noncomputable section

variable {B I : Type} [MeasurableSpace B] [LinearOrder I] [Countable I] [WellFoundedLT I]
  {T : B → W → ℕ → Prop} (m : ∀ u n, MeasurableSet {b | T b u n})
  {A : I → B → W → B → W → Prop}
  (step : ∀ i b u c v, A i b u c v ↔ (∀ n, T b u n ↔ T c v n) ∧ ∀ j : Iio i,
    (∀ a, ∃ d, A j.val b (a::u) c (d::v)) ∧ (∀ d, ∃ a, A j.val b (a::u) c (d::v)))

local notation "G" => graph (I := I) T m
local notation "V" => val (I := I) T m

def incl (A : I → B → W → B → W → Prop) (i : I) (b c : B) :=
  ∀ u, ∃ v, A i b u c v

include step in
theorem wordEq (i : I) (b : B) (u : W) (c : B) (v : W) :
    V b (word i u) = V c (word i v) ↔ A i b u c v := by
  induction i using WellFoundedLT.induction generalizing u v with
  | ind i ih =>
    rw [← (G).ext.eq_iff,Set.Subset.antisymm_iff,moves,moves,step]
    constructor
    · rintro ⟨⟨f,x⟩,g,y⟩
      refine ⟨fun n => ⟨f n,g n⟩,fun j => ⟨fun a => ?_,fun d => ?_⟩⟩
      · obtain ⟨d,h⟩ := x j a
        exact ⟨d,(ih _ j.property _ _).mp h⟩
      · obtain ⟨a,h⟩ := y j d
        exact ⟨a,(ih _ j.property _ _).mp h.symm⟩
    · rintro ⟨f,x⟩
      refine ⟨⟨fun n => (f n).mp,fun j a => ?_⟩,fun n => (f n).mpr,fun j d => ?_⟩
      · obtain ⟨d,h⟩ := (x j).1 a
        exact ⟨d,(ih _ j.property _ _).mpr h⟩
      · obtain ⟨a,h⟩ := (x j).2 d
        exact ⟨a,((ih _ j.property _ _).mpr h).symm⟩

include step in
theorem rootSub (b c : B) :
    (G).kids (V b none) ⊆ (G).kids (V c none) ↔ ∀ i, incl A i b c := by
  rw [sub]
  constructor
  · intro h i u
    obtain ⟨s,_,e⟩ := h (word i u) trivial
    obtain ⟨v,rfl⟩ := wordTag T m e
    exact ⟨v,(wordEq m step _ _ _ _ _).mp e⟩
  · rintro h (_|(n|⟨i,u⟩)) ha
    · exact False.elim ha
    · exact ⟨base n,trivial,baseEq T m _ _ _⟩
    · obtain ⟨v,hv⟩ := h i u
      exact ⟨word i v,trivial,(wordEq m step _ _ _ _ _).mpr hv⟩

variable {E : Setoid B} (cl : ∀ b c, E.r b c ↔ ∀ i, incl A i b c ∧ incl A i c b)
include step cl in
theorem roots (b c : B) : E.r b c ↔ (G).same (b,0) (c,0) := by
  have z (a : B) : (G).node (a,0) = V a none := by
    unfold val
    rw [← zero,Equiv.symm_apply_apply]
  rw [cl,← (G).eq_iff,z,z,← (G).ext.eq_iff,Set.Subset.antisymm_iff,
    rootSub m step,rootSub m step]
  exact forall_and

local notation "H" => Graph.host G (roots m step cl)
local notation "Q" => Quotient.mk E

theorem finiteSub (n : ℕ) (b c : B) : (H).L (low n) (Q b) ⊆ (H).L (low n) (Q c) := by
  rw [Graph.subset]
  intro k hk
  change ht (idx I k) = low n at hk
  have e : idx I k = base n := by
    generalize idx I k = t at hk ⊢
    rcases t with _|(d|⟨j,v⟩)
    · exact (ne_of_gt (Sum.Lex.inl_lt_inr _ _) hk).elim
    · have en : d = n := Sum.inl.inj (toLex.injective hk)
      rw [en]
    · exact (ne_of_gt (Sum.Lex.inl_lt_inr _ _) hk).elim
  have g := baseEq (I := I) T m b c n
  unfold val at g
  rw [← e,Equiv.symm_apply_apply] at g
  exact ⟨k,(G).eq_iff.mp g⟩

theorem levelSub (i : I) (b c : B) :
    (H).L (high i) (Q b) ⊆ (H).L (high i) (Q c) ↔ incl A i b c := by
  rw [Graph.subset]
  constructor
  · intro h u
    obtain ⟨l,e⟩ := h ((idx I).symm (word i u)) (by
      change ht (idx I ((idx I).symm (word i u))) = high i
      rw [Equiv.apply_symm_apply]; rfl)
    have eq : V b (word i u) = V c (idx I l) := by
      unfold val
      rw [Equiv.symm_apply_apply]
      exact (G).eq_iff.mpr e
    obtain ⟨v,f⟩ := wordTag T m eq
    rw [f] at eq
    exact ⟨v,(wordEq m step _ _ _ _ _).mp eq⟩
  · intro h k hk
    change ht (idx I k) = high i at hk
    have e : ∃ u, idx I k = word i u := by
      generalize idx I k = t at hk ⊢
      rcases t with _|(d|⟨j,u⟩)
      · exact (ne_of_gt (high_lt i) hk).elim
      · exact (ne_of_lt (Sum.Lex.inl_lt_inr _ _) hk).elim
      · have en : j = i := WithTop.coe_injective (Sum.inr.inj (toLex.injective hk))
        exact ⟨u,by rw [en]⟩
    obtain ⟨u,f⟩ := e
    obtain ⟨v,hv⟩ := h u
    have g := (wordEq m step _ _ _ _ _).mpr hv
    unfold val at g
    rw [← f,Equiv.symm_apply_apply] at g
    exact ⟨_,(G).eq_iff.mp g⟩

theorem agree (i : I) (b c : B) :
    (H).L (high i) (Q b) = (H).L (high i) (Q c) ↔ incl A i b c ∧ incl A i c b := by
  rw [Set.Subset.antisymm_iff,levelSub m step cl,levelSub m step cl]

theorem pair (b c : B) : (H).edge (Q b) (Q c) ↔
    ∃ i, (∀ j < i, incl A j b c ∧ incl A j c b) ∧
      ¬(incl A i b c ∧ incl A i c b) ∧ (incl A i b c ∨ incl A i c b) := by
  have fixed (n : ℕ) : (H).L (low n) (Q b) = (H).L (low n) (Q c) :=
    Subset.antisymm (finiteSub m step cl n b c) (finiteSub m step cl n c b)
  constructor
  · rintro ⟨ne,l,⟨diff,prior⟩,d⟩
    induction l using casesL with
    | a n => exact (diff (fixed n)).elim
    | b i =>
      refine ⟨i,fun j lt => (agree m step cl j b c).mp (prior _
        (Sum.Lex.inr_lt_inr_iff.mpr (WithTop.coe_lt_coe.mpr lt))),
        mt (agree m step cl i b c).mpr diff,?_⟩
      exact (or_congr (levelSub m step cl i b c) (levelSub m step cl i c b)).mp d
    | c =>
      exact (ne (@Quotient.sound _ E b c ((cl b c).mpr fun i =>
        (agree m step cl i b c).mp (prior _ (high_lt i))))).elim
  · rintro ⟨i,prior,diff,d⟩
    refine ⟨fun e => diff ((cl b c).mp (Quotient.exact e) i),high i,
      ⟨mt (agree m step cl i b c).mp diff,?_⟩,
      (or_congr (levelSub m step cl i b c) (levelSub m step cl i c b)).mpr d⟩
    intro l lt
    induction l using casesL with
    | a n => exact fixed n
    | b j => exact (agree m step cl j b c).mpr (prior j
        (WithTop.coe_lt_coe.mp (Sum.Lex.inr_lt_inr_iff.mp lt)))
    | c => exact (lt_asymm lt (high_lt i)).elim

theorem sameHost :
    (H).Reader Q ∧ (H).subTests Q ∧
    ∀ c, Copy Q c → ∀ i, MeasurableSet {p : Names × Names |
      (H).L i (c (x p.1)) = (H).L i (c (x p.2))} :=
  (G).actual (roots m step cl)

end
end InvariantsUniversality.CountArity.Dock.Ranked
