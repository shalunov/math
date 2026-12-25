import IUGregoryActualHCHullRankBits

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace CountableActualHCPresentation

variable {H : Set ActualHC} (N : CountableActualHCPresentation H)

theorem actual_pairs : ∀ a b,∃ p,ModelsSetPair (rawMem N.memBits) p a b := by
  intro a b
  obtain ⟨p,hp⟩ := N.covers (N.closed.ordered_pair_closed (a:=N.value a) (b:=N.value b)
    (N.address a).property (N.address b).property)
  obtain ⟨s,hs⟩ := N.down p (HCUniverse.singleton (N.value a)) (by
    rw [hp]
    exact (HCUniverse.mem_orderedPair _ _ _).mpr (Or.inl rfl))
  obtain ⟨t,ht⟩ := N.down p (HCUniverse.unorderedPair (N.value a) (N.value b)) (by
    rw [hp]
    exact (HCUniverse.mem_orderedPair _ _ _).mpr (Or.inr rfl))
  refine ⟨p,s,t,?_,?_,?_⟩
  · intro x
    rw [N.raw_mem,hs,HCUniverse.mem_singleton]
    exact N.value.injective.eq_iff
  · intro x
    rw [N.raw_mem,ht,HCUniverse.mem_unorderedPair]
    exact or_congr N.value.injective.eq_iff N.value.injective.eq_iff
  · intro x
    rw [N.raw_mem,hp,HCUniverse.mem_orderedPair,←hs,←ht]
    exact or_congr N.value.injective.eq_iff N.value.injective.eq_iff

theorem actual_unions : HasInternalUnion (rawMem N.memBits) := by
  intro a
  obtain ⟨b,hb⟩ := N.covers (N.closed.union_closed (N.address a).property)
  refine ⟨b,fun z=>?_⟩
  rw [N.raw_mem,hb]
  change (N.value z).val∈ZFSet.sUnion (N.value a).val ↔ _
  constructor
  · intro hz
    obtain ⟨y,hy,hz'⟩ := ZFSet.mem_sUnion.mp hz
    let Y : ActualHC := ⟨y,(N.value a).property.child hy⟩
    obtain ⟨i,hi⟩ := N.down a Y hy
    refine ⟨i,(N.raw_mem i a).mpr ?_,(N.raw_mem z i).mpr ?_⟩
    · rw [hi]
      exact hy
    · rw [hi]
      exact hz'
  · rintro ⟨i,hi,hz⟩
    exact ZFSet.mem_sUnion.mpr ⟨(N.value i).val,(N.raw_mem i a).mp hi,(N.raw_mem z i).mp hz⟩

theorem actual_separates : SeparatesBoundedPredicates (rawMem N.memBits) := by
  intro n q t a
  have h := N.closed.separation_closed q (s:=N.value∘t) (a:=N.value a)
    (fun i=>(N.address (t i)).property) (N.address a).property
  obtain ⟨b,hb⟩ := N.covers h
  refine ⟨b,fun x=>?_⟩
  have same : N.value∘Fin.snoc t x=Fin.snoc (N.value∘t) (N.value x) := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_ ) i <;> simp [Function.comp_apply]
  have read := N.readDelta q (Fin.snoc t x)
  rw [same] at read
  rw [N.raw_mem,hb,hcBoundedSeparate_spec]
  exact and_congr (N.raw_mem x a).symm read.symm

theorem actual_rank_collections (e : ℕ≃N.RankSet) :
    ∀ n q s,CollectsStrongly (N.code e).R ((N.code e).Minimum n q s) := by
  intro n q s a ready
  let Q (x y : ActualHC) := q.realize hcMem (Fin.append (N.value∘s) ![x,y])
  have read (x y : ℕ) : (N.code e).Datum n q s x y ↔ Q (N.value x) (N.value y) := by
    have same : N.value∘Fin.append s ![x,y]=Fin.append (N.value∘s) ![N.value x,N.value y] := by
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simp [Function.comp_apply,Fin.append_left]
      · fin_cases j <;> simp [Function.comp_apply,Fin.append_right]
    change q.realize (rawMem N.memBits) (Fin.append s ![x,y]) ↔
      q.realize hcMem (Fin.append (N.value∘s) ![N.value x,N.value y])
    rw [←same]
    exact N.readDelta q _
  have total (x : ActualHC) (hx : hcMem x (N.value a)) : ∃ y,Q x y := by
    obtain ⟨i,rfl⟩ := N.down a x hx
    obtain ⟨j,hj⟩ := ready i ((N.raw_mem i a).mpr hx)
    exact ⟨N.value j,(read i j).mp hj.1⟩
  have minExists (x : ActualHC) (hx : hcMem x (N.value a)) :
      ∃ y,rankMinimum HCUniverse.rank Q x y := by
    let wf : WellFounded (fun y z : ActualHC=>HCUniverse.rank y<HCUniverse.rank z) :=
      InvImage.wf HCUniverse.rank wellFounded_lt
    obtain ⟨y0,hy0⟩ := total x hx
    obtain ⟨y,hy,hm⟩ := wf.has_min {y | Q x y} ⟨y0,hy0⟩
    exact ⟨y,hy,fun z hz=>le_of_not_gt (hm z hz)⟩
  let B := hcBoundedRankCollect n q (N.value∘s) (N.value a)
  have spec :
      (∀ x,hcMem x (N.value a)→∃ y,hcMem y B ∧ rankMinimum HCUniverse.rank Q x y) ∧
      (∀ y,hcMem y B→∃ x,hcMem x (N.value a) ∧ rankMinimum HCUniverse.rank Q x y) := by
    have h := Classical.choose_spec
      (HCUniverse.collects_strongly_rank_minimum_actual Q (N.value a) minExists)
    simpa only [B,hcBoundedRankCollect,Q,dite_eq_left minExists] using h
  obtain ⟨b,hb⟩ := N.covers (N.closed.rank_collect_closed q (s:=N.value∘s) (a:=N.value a)
    (fun i=>(N.address (s i)).property) (N.address a).property)
  have reflect (x y : ℕ) (h : rankMinimum HCUniverse.rank Q (N.value x) (N.value y)) :
      (N.code e).Minimum n q s x y := by
    refine ⟨(read x y).mpr h.1,fun z hz=>?_⟩
    apply (N.code_le e _ _).mpr
    change (e (N.rankAddress e y)).val≤(e (N.rankAddress e z)).val
    rw [N.rankAddress_read,N.rankAddress_read]
    exact h.2 _ ((read x z).mp hz)
  refine ⟨b,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hY⟩ := spec.1 (N.value x) ((N.raw_mem x a).mp hx)
    have hY' : hcMem y (N.value b) := hb.symm ▸ hy
    obtain ⟨i,rfl⟩ := N.down b y hY'
    exact ⟨i,(N.raw_mem i b).mpr hY',reflect x i hY⟩
  · intro y hy
    change N.value b=B at hb
    have hy' : hcMem (N.value y) B := hb ▸ (N.raw_mem y b).mp hy
    obtain ⟨x,hx,hX⟩ := spec.2 (N.value y) hy'
    obtain ⟨i,rfl⟩ := N.down a x hx
    exact ⟨i,(N.raw_mem i a).mpr hx,reflect i y hX⟩

theorem code_satisfies_actual_native_axioms (e : ℕ≃N.RankSet) : (N.code e).ExactNativeAxioms :=
  ⟨N.standard,N.extensional,N.actual_pairs,N.actual_separates,N.actual_unions,N.code_order e,
    N.rank_up e,N.rank_cofinal e,N.actual_rank_collections e⟩

end CountableActualHCPresentation
end InvariantsUniversality.GregoryFragment
