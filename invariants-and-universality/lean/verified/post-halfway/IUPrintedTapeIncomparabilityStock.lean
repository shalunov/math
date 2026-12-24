import IUFSStrictnessVirtualBaire
import Mathlib.Topology.Perfect

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace TapeIncomparability

def swapBlockFun (N i : ℕ) :=
  if i<N then i+N else if i<2*N then i-N else i

theorem swapBlock_involutive (N : ℕ) : Involutive (swapBlockFun N) := by
  intro i
  unfold swapBlockFun
  split_ifs <;> omega

def swapBlock (N : ℕ) : Equiv.Perm ℕ :=
  (swapBlock_involutive N).toPerm (swapBlockFun N)

variable {Y : Type u} [TopologicalSpace Y]

def permute (e : Equiv.Perm ℕ) : (ℕ→Y) ≃ₜ (ℕ→Y) :=
  (Homeomorph.piCongrLeft (Y:=fun _=>Y) e).symm

theorem permute_eq (e : Equiv.Perm ℕ) (x : ℕ→Y) (i : ℕ) :
    permute e x i=x (e i) :=
  congrFun (congrFun (Homeomorph.piCongrLeft_symm_apply (Y:=fun _=>Y) e) x) i

theorem permute_some (U V : Set (ℕ→Y)) (oU : IsOpen U) (oV : IsOpen V)
    (nU : U.Nonempty) (nV : V.Nonempty) :
    ∃ e : Equiv.Perm ℕ, (U∩(permute (Y:=Y) e) ⁻¹' V).Nonempty := by
  obtain ⟨x,hx⟩ := nU
  obtain ⟨y,hy⟩ := nV
  obtain ⟨f,C,hC,hsub⟩ := isOpen_pi_iff.mp oU x hx
  obtain ⟨g,D,hD,hDsub⟩ := isOpen_pi_iff.mp oV y hy
  let N := (f ∪ g).sup id + 1
  have ltF (j : ℕ) (hj : j∈f) : j<N :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_union_left g hj))
  have ltG (j : ℕ) (hj : j∈g) : j<N :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_union_right f hj))
  let z (k : ℕ) : Y := if k<N then x k else y (k-N)
  refine ⟨swapBlock N,⟨z,hsub ?_,hDsub ?_⟩⟩
  · intro j hj
    simpa only [z,ite_eq_left (ltF j hj)] using (hC j hj).2
  · intro j hj
    have e : swapBlock N j = j+N := ite_eq_left (ltG j hj)
    change permute (swapBlock N) z j ∈ D j
    rw [permute_eq,e]
    have h : ¬j+N<N := by omega
    simpa only [z,ite_eq_right h,Nat.add_sub_cancel] using (hD j hj).2

/-- The independent reindexing action has category zero-one on a pair
of tapes. This is a finite-block argument, with no quotient hypothesis. -/
theorem tape_pair_invariant_residual [BaireSpace ((ℕ→Y)×(ℕ→Y))]
    (R : (ℕ→Y)→(ℕ→Y)→Prop) (hR : BaireMeasurableSet {p : (ℕ→Y)×(ℕ→Y) | R p.1 p.2})
    (inv : ∀ (p q : Equiv.Perm ℕ) x y,R (permute p x) (permute q y) ↔ R x y)
    (nR : ¬IsMeagre {p : (ℕ→Y)×(ℕ→Y) | R p.1 p.2}) :
    VirtualBaire.RectComeager univ univ R := by
  have hNR : ¬IsMeagre (((univ : Set (ℕ→Y))×ˢ(univ : Set (ℕ→Y)))∩{p : (ℕ→Y)×(ℕ→Y) | R p.1 p.2}) :=
    by simpa only [univ_prod_univ,univ_inter] using nR
  obtain ⟨U,V,oU,nU,oV,nV,_,_,ht⟩ :=
    VirtualBaire.local_comeager_rectangle_of_nonmeagre isOpen_univ isOpen_univ hR hNR
  refine VirtualBaire.rect_generic_of_dense_local isOpen_univ isOpen_univ hR ?_
  intro U₀ V₀ oU₀ nU₀ oV₀ nV₀ _ _
  obtain ⟨p,hp⟩ := permute_some U₀ U oU₀ oU nU₀ nU
  obtain ⟨q,hq⟩ := permute_some V₀ V oV₀ oV nV₀ nV
  let E : ((ℕ→Y)×(ℕ→Y)) ≃ₜ ((ℕ→Y)×(ℕ→Y)) := (permute p).prodCongr (permute q)
  refine ⟨_,_,oU₀.inter (oU.preimage (permute p).continuous),hp,
    oV₀.inter (oV.preimage (permute q).continuous),hq,inter_subset_left,inter_subset_left,?_⟩
  unfold VirtualBaire.RectComeager at ht ⊢
  apply (ht.preimage_of_isOpenMap E.continuous E.isOpenMap).mono
  intro z hz
  change (permute p z.1,permute q z.2)∈U×ˢV \ {s : (ℕ→Y)×(ℕ→Y) | R s.1 s.2}
  exact ⟨⟨hz.1.1.2,hz.1.2.2⟩,fun hr=>hz.2 ((inv p q z.1 z.2).mp hr)⟩

theorem tapePair_range_perm (e : Equiv.Perm ℕ) (x : ℕ→Y) :
    range (permute e x)=range x := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    rw [permute_eq]
    exact mem_range_self _
  · rintro ⟨i,rfl⟩
    exact ⟨e.symm i,by rw [permute_eq,e.apply_symm_apply]⟩

theorem tapePair_comparison_incomparable
    [T2Space Y] [Nonempty Y] [PerfectSpace Y] [BaireSpace ((ℕ→Y)×(ℕ→Y))]
    {Z : Type*} (F : (ℕ→Y)→ℕ→Z)
    (hB : BaireMeasurableSet {p : (ℕ→Y)×(ℕ→Y) | range (F p.1)⊆range (F p.2)})
    (exactF : ∀ x y,range (F x)=range (F y)↔range x=range y) :
    ∃ x y,¬range (F x)⊆range (F y) ∧ ¬range (F y)⊆range (F x) := by
  let P (x y : ℕ→Y) := range (F x)⊆range (F y)
  have inv (p q : Equiv.Perm ℕ) (x y : ℕ→Y) : P (permute p x) (permute q y)↔P x y := by
    unfold P
    rw [(exactF _ _).mpr (tapePair_range_perm p x),(exactF _ _).mpr (tapePair_range_perm q y)]
  have disj : VirtualBaire.RectComeager (univ : Set (ℕ→Y)) univ
      (fun x y=>∀ i j,x i≠y j) := by
    apply VirtualBaire.RectComeager.all
    intro i
    apply VirtualBaire.RectComeager.all
    intro j
    let π : (ℕ→Y)×(ℕ→Y)→Y×Y := Prod.map (Function.eval i) (Function.eval j)
    have ho : IsOpen {p : Y×Y| p.1≠p.2} := isOpen_ne_fun continuous_fst continuous_snd
    have hd : Dense {p : Y×Y| p.1≠p.2} := by
      rw [dense_iff_inter_open]
      intro O oO nO
      obtain ⟨⟨a,b⟩,hab⟩ := nO
      by_cases he : a=b
      · subst b
        obtain ⟨U,V,_,oV,ha,hb,hsub⟩ := isOpen_prod_iff.mp oO a a hab
        obtain ⟨v,hv,hne⟩ := accPt_iff_nhds.mp (oV.preperfect a hb) V (oV.mem_nhds hb)
        exact ⟨(a,v),hsub ⟨ha,hv.1⟩,Ne.symm hne⟩
      · exact ⟨(a,b),hab,he⟩
    have hp : Continuous π := (continuous_apply i).prodMap (continuous_apply j)
    have op : IsOpenMap π := (isOpenMap_eval i).prodMap (isOpenMap_eval j)
    have ho' := ho.preimage hp
    have hd' := hd.preimage op
    have hr : π ⁻¹' {p : Y×Y | p.1≠p.2} ∈ residual _ := residual_of_dense_open ho' hd'
    unfold VirtualBaire.RectComeager
    rw [IsMeagre]
    convert hr using 1
    ext z
    change ¬((z.1∈(univ : Set (ℕ→Y)) ∧ z.2∈(univ : Set (ℕ→Y))) ∧ ¬z.1 i≠z.2 j) ↔ z.1 i≠z.2 j
    simp
  have hMP : IsMeagre {p : (ℕ→Y)×(ℕ→Y) | P p.1 p.2} := by
    by_contra nP
    have hC := tape_pair_invariant_residual P hB inv nP
    have eq := hC.forward (Q:=P) (fun _ _ _ _ h=>h)
    have eq' := hC.flip
    have neq := disj.forward (Q:=fun x y=> range x≠range y) (fun x _ y _ h e=>by
      obtain ⟨j,hj⟩ : x 0∈range y := e ▸ mem_range_self 0
      exact h 0 j hj.symm)
    apply not_isMeagre_of_isOpen (isOpen_univ : IsOpen (univ : Set ((ℕ→Y)×(ℕ→Y)))) univ_nonempty
    apply ((eq.union eq').union neq).mono
    rintro ⟨x,y⟩ _
    by_cases hx : P x y
    · by_cases hy : P y x
      · exact Or.inr ⟨⟨mem_univ _,mem_univ _⟩,fun e=>e ((exactF x y).mp (Subset.antisymm hx hy))⟩
      · exact Or.inl (Or.inr ⟨⟨mem_univ _,mem_univ _⟩,hy⟩)
    · exact Or.inl (Or.inl ⟨⟨mem_univ _,mem_univ _⟩,hx⟩)
  have hRev : IsMeagre {p : (ℕ→Y)×(ℕ→Y) | P p.2 p.1} :=
    hMP.preimage_of_isOpenMap continuous_swap (Homeomorph.prodComm _ _).isOpenMap
  have hU := (hMP.union hRev)
  by_contra! hn
  apply not_isMeagre_of_isOpen (isOpen_univ : IsOpen (univ : Set ((ℕ→Y)×(ℕ→Y)))) univ_nonempty
  apply hU.mono
  rintro ⟨x,y⟩ _
  by_cases h : P x y
  · exact Or.inl h
  · right
    exact hn x y h

end TapeIncomparability
end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.TapeIncomparability.tapePair_comparison_incomparable
