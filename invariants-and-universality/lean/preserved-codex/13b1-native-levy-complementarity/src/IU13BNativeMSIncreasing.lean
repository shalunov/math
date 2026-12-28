import IU13BNativeMSDiagonal

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def IncreasingWord (M : ZFCModel.{0}) (n a : M.obj) : Prop :=
  ∀ i j, M.mem j n → M.mem i j → M.mem (M.app a i) (M.app a j)

theorem word_ordinal_above {k U n a : M.obj} (hU : Ultra M k U)
    (hk : M.Ordinal k) (nk : M.mem n k) (ma : M.Map a n k) :
    LargePred M U (fun b => ∀ i, M.mem i n → M.mem (M.app a i) b) := by
  obtain ⟨R,r⟩ := M.relate n U (M.env a)
    (fun q => ∀ b, M.mem b (q 1) → ∃ c, M.atPair (q 2) (q 0) c ∧ M.mem c b)
    (by sets16410)
  change M.Rel n U R (fun i Y => ∀ b, M.mem b Y → ∃ c, M.atPair a i c ∧ M.mem c b) at r
  obtain ⟨F,f,h⟩ := select r (by
    intro i hi
    have ai := ma.2 _ hi
    obtain ⟨d,hd,cd⟩ := measure_bound_has_later hU hk ai.1
    obtain ⟨Y,hy,p⟩ := ultra_tail hU hk hd
    refine ⟨Y,hy,fun b hb => ⟨_,ai.2,?_⟩⟩
    rcases hk.2.2 _ _ ai.1 (hU.sets _ hy _ hb) with e | e | e
    · exact (p _ hb (e ▸ cd)).elim
    · exact e
    · exact (p _ hb (hk.2.1 _ hd _ cd _ e)).elim)
  obtain ⟨Y,hy,p⟩ := hU.complete n F nk f
  refine ⟨Y,hy,fun b hb i hi => ?_⟩
  obtain ⟨c,ca,cb⟩ := h _ hi _ (p _ hi _ hb)
  exact (map_at ma ca).symm ▸ cb

theorem increasing_successor {k U n μ X ν : M.obj} (hU : Ultra M k U)
    (hk : M.Ordinal k) (nw : M.mem n M.omega) (kw : M.mem M.omega k)
    (hδ : PowerScope M n k μ)
    (hX : ∀ t, M.mem t X ↔ M.Map t (M.succ n) k)
    (hν : FiniteSuccSpec M n U μ X ν)
    (hinc : LargePred M μ (IncreasingWord M n)) :
    LargePred M ν (IncreasingWord M (M.succ n)) := by
  obtain ⟨D,hD⟩ := M.cut X (M.env (M.succ n))
    (fun q => ∀ i j, M.mem j (q 1) → M.mem i j → ∃ a b, M.atPair (q 0) i a ∧
      M.atPair (q 0) j b ∧ M.mem a b) (by sets16410)
  change ∀ t, M.mem t D ↔ M.mem t X ∧ ∀ i j, M.mem j (M.succ n) → M.mem i j →
    ∃ a b, M.atPair t i a ∧ M.atPair t j b ∧ M.mem a b at hD
  have code t (tx : M.mem t X) : M.mem t D ↔ IncreasingWord M (M.succ n) t := by
    have mt := (hX _).mp tx
    constructor
    · intro dt i j hj hi
      obtain ⟨a,b,ta,tb,ab⟩ := ((hD _).mp dt).2 _ _ hj hi
      rw [map_at mt ta,map_at mt tb]
      exact ab
    · intro inc
      refine (hD _).mpr ⟨tx,fun i j hj hi => ?_⟩
      have is := (M.omega_ord.2.1 _ (M.laws.infinity.1.2 _ nw)) _ hj _ hi
      exact ⟨_,_,(mt.2 _ is).2,(mt.2 _ hj).2,inc _ _ hj hi⟩
  refine ⟨D,(hν _).mpr ⟨fun t ht => ((hD _).mp ht).1,?_⟩,
    fun t ht => (code _ ((hD _).mp ht).1).mp ht⟩
  obtain ⟨A,hA,aInc⟩ := hinc
  refine ⟨A,hA,fun a ha => ?_⟩
  have am := hδ _ _ hA ha
  obtain ⟨B,hB,bAbove⟩ := word_ordinal_above hU hk (hk.1 _ kw _ nw) am
  refine ⟨B,hB,fun b hb => ?_⟩
  obtain ⟨t,tm,ta⟩ := appendAt_exists am (hU.sets _ hB _ hb)
  refine ⟨t,(code _ ((hX _).mpr tm)).mpr ?_,ta⟩
  have agree i (hi : M.mem i n) : M.app t i = M.app a i :=
    map_at tm (ta.1 _ (am.2 _ hi).2)
  intro i j hj hi
  rcases (M.mem_succ _ _).mp hj with jn|rfl
  · rw [agree _ (M.omega_ord.2.1 _ nw _ jn _ hi),agree _ jn]
    exact aInc _ ha _ _ jn hi
  · rw [agree _ hi,map_at tm ta.2]
    exact bAbove _ hb _ hi

end IU13B1.Large
