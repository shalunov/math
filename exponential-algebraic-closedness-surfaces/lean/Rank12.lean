module
public import Coset12
@[expose] public section
noncomputable section
open Set Cardinal
namespace EAC.ResultI.Count.HP.Path.Relative

variable {n r d : ℕ} {U : Set (Point n)} {o : Point n}
  {S : Rows r n} {D : Rows n r}
  {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem block_id (n : ℕ) : block (1 : Rows n n) = coords := by
  funext p
  simp [block,pairMap]

theorem project_upper (hc : ClosedG U) (hi : Irred U) (h : AtLeast (imageClosure U S) coords d) :
    AtLeast U coords d := by
  apply with_generic hi
  intro K _ _ _ q hq
  obtain ⟨s,hs⟩ := h
  have hl := rank_low (F := block S) hc hq (d := d) (fun i => clear_pair S (Poly.x i))
    (show AtLeast U (block S) d from by
      refine ⟨s,?_⟩
      intro f hf hh
      apply hs f hf
      intro p hp
      exact hp.2 _ (hf.comp (fun x i => x (s i)) (fun _ => Poly.x _)) hh)
  have incl : ran q (block S) ⊆ (geom K).closure (ran q coords) := by
    rintro _ ⟨i,rfl⟩
    rw [geom,AlgebraicIndependent.matroid_closure_eq]
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    have e := block_comp hc hq (1 : Rows n n) S i
    rw [Matrix.mul_one,block_id] at e
    exact e
  exact rank_high hq (hl.trans (((geom K).cRk_mono incl).trans ((geom K).cRk_closure _).le))

theorem Split.coord_span (h : Split U o S D) (hc : ClosedG U) (hf : Frozen U o)
    (hq : Generic U q) : ran q coords ⊆ (geom K).closure (ran q (block S)) := by
  let b := offset S D o
  let L := Algebra.adjoin ℂ (ran q (block S))
  have const (c : ℂ) : IsAlgebraic L (algebraMap ℂ K c) :=
    isAlgebraic_algebraMap (algebraMap ℂ L c)
  rw [geom,AlgebraicIndependent.matroid_closure_eq]
  rintro _ ⟨(i|i),rfl⟩
  · apply (Subalgebra.mem_algebraicClosure _ _).mpr
    have e : q (fun p => coords p (.inl i)) = algebraMap ℂ K (b i) +
        q (fun p => block (D*S) p (.inl i)) := by
      rw [← q.commutes,← map_add]
      apply q_zero hq
      intro p hp
      change p.1 i = b i + addMap (D*S) p.1 i
      rw [add_comp]
      exact (congrFun (congrArg Prod.fst (h.inverse hc hf p hp)) i).symm
    change IsAlgebraic L (q (fun p => coords p (.inl i)))
    rw [e]
    exact (const _).add (block_comp hc hq S D (.inl i))
  apply (Subalgebra.mem_algebraicClosure _ _).mpr
  have e : q (fun p => coords p (.inr i)) = algebraMap ℂ K (expo b i) *
      q (fun p => block (D*S) p (.inr i)) := by
    rw [← q.commutes,← map_mul]
    apply q_zero hq
    intro p hp
    change p.2 i = expo b i * monMap (D*S) p.2 i
    rw [mon_comp D S (hc.1 p hp)]
    exact (congrFun (congrArg Prod.snd (h.inverse hc hf p hp)) i).symm
  change IsAlgebraic L (q (fun p => coords p (.inr i)))
  rw [e]
  exact (const _).mul (block_comp hc hq S D (.inr i))

theorem Split.fold (h : Split U o S D) (hc : ClosedG U) (hi : Irred U)
    (hf : Frozen U o) (lo : AtLeast U coords r) (up : ¬ AtLeast U coords (r+1)) :
    Fold (imageClosure U S) := by
  refine ⟨?_,fun hu => up (project_upper hc hi hu)⟩
  apply with_generic hi
  intro K _ _ _ q hq
  have hl := rank_low (F := coords) hc hq
    (fun i => ⟨_,_,Poly.x i,Poly.c 1,fun p _ => ⟨one_ne_zero,mul_one _⟩⟩) lo
  have incl := h.coord_span hc hf hq
  obtain ⟨s,hs⟩ := rank_high (F := block S) (d := r) hq
    (hl.trans (((geom K).cRk_mono incl).trans ((geom K).cRk_closure _).le))
  exact ⟨s,fun f hg hz => hs _ hg fun p hp => hz _ (map_into hc S hp)⟩

theorem Split.additive (h : Split U o S D) (hc : ClosedG U) (hi : Irred U)
    (hf : Frozen U o) (hd : AddDim U 1) : AddDim (imageClosure U S) 1 := by
  apply with_generic hi
  intro K _ _ _ q hq
  refine ⟨?_,fun hu => hd.2 (rank_high hq ((projected_low hc hq hu).trans
    (((geom K).cRk_mono (additive_span q S)).trans ((geom K).cRk_closure _).le)))⟩
  have hl := rank_low (F := Prod.fst) hc hq
    (fun i => ⟨_,_,Poly.x (.inl i),Poly.c 1,fun p _ => ⟨one_ne_zero,mul_one _⟩⟩) hd.1
  let L := Algebra.adjoin ℂ (axSet q S)
  have incl : ran q Prod.fst ⊆ (geom K).closure (axSet q S) := by
    rintro _ ⟨i,rfl⟩
    rw [geom,AlgebraicIndependent.matroid_closure_eq]
    let b := offset S D o
    have e : q (fun p => p.1 i) = algebraMap ℂ K (b i) +
        ∑ j, algebraMap ℂ K (D i j) * q (fun p => addMap S p.1 j) := by
      simp_rw [← q.commutes,← map_mul,← map_sum,← map_add]
      apply q_zero hq
      intro p hp
      simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
      exact (congrFun (congrArg Prod.fst (h.inverse hc hf p hp)) i).symm
    have hm : q (fun p => p.1 i) ∈ L := by
      rw [e]
      refine L.add_mem (L.algebraMap_mem _) (L.sum_mem fun j _ => ?_)
      exact L.mul_mem (L.algebraMap_mem _) (Algebra.subset_adjoin ⟨j,rfl⟩)
    exact (Subalgebra.algebraicClosure L K).algebraMap_mem (⟨_,hm⟩ : L)
  obtain ⟨s,hs⟩ := rank_high (F := fun p => addMap S p.1) (d := 1) hq
    (hl.trans (((geom K).cRk_mono incl).trans ((geom K).cRk_closure _).le))
  exact ⟨s,fun f hg hz => hs _ hg fun p hp => hz _ (map_into hc S hp)⟩

end EAC.ResultI.Count.HP.Path.Relative
end
