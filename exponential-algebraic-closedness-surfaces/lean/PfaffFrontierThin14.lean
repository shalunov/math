module
public import PfaffCriticalPatch14
public import Mathlib.Topology.Baire.Lemmas
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
variable {I:Type} {m n d N:ℕ} {Q:labels m n→TConstraint I d}
variable (a:Patch I (labels m n) d N Q)

def Patch.section (q:I→ℝ) := {x∈a.dom q | a.fn q Sum.inl x = 0}
def Patch.output (q:I→ℝ) := a.fn q Sum.inr '' a.section q
def Patch.critical (q:I→ℝ) (j:Fin n) :=
    a.fn q Sum.inr '' {x∈a.section q | a.R q j x}

theorem Patch.oriented (hn:0<N) (q:I→ℝ) (j:Fin n) (y:Space n) :
    {t:ℝ | Function.update y j t∈a.critical q j}.Countable := by
  classical
  let g:=a.fn q (dropRow (m:=m) j)
  let z:minus m n j→ℝ := Sum.elim (fun _=>0) (fun k=>y k.1)
  let S: Set (Space a.width) := {x ∈ a.dom q | g x=z ∧ a.R q j x}
  let h:=a.val q (.inr j)
  have loc : ∀ x ∈ S,{w | h w=h x} ∈ 𝓝[S] x := by
    intro x hx
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (a.local_constant hn q hx.1 j hx.2.2),self_mem_nhdsWithin] with w hw hs
    exact hw (hs.2.1.trans hx.2.1.symm)
  obtain ⟨K,_,ck,cov⟩:=TopologicalSpace.countable_cover_nhdsWithin loc
  apply (ck.image h).mono
  intro t ht
  obtain ⟨x,⟨⟨hx,zero⟩,red⟩,eq⟩:=ht
  have xs:x∈S := by
    refine ⟨hx,?_,red⟩
    funext l;cases l with
    | inl k=>exact congrFun zero k
    | inr k=>change a.fn q Sum.inr x k.1=y k.1
             simpa only [Function.update_of_ne k.2] using congrFun eq k.1
  obtain ⟨w,hw,wx⟩:=mem_iUnion₂.mp (cov xs)
  exact ⟨w,hw,wx.symm.trans (by change a.fn q Sum.inr x j=t;simpa only [Function.update_self] using congrFun eq j)⟩

theorem Patch.thin (hn:0<N) (q:I→ℝ) (j:Fin n) : interior (a.critical q j)=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  let line:=Function.update y j
  have ct:Continuous line:=by
    apply continuous_pi
    intro k;by_cases e:k=j
    · subst k;simp only [line,Function.update_self];exact continuous_id
    simpa only [line,Function.update_of_ne e] using (continuous_const : Continuous (fun _:ℝ=>y k))
  have ly:line (y j)=y:=Function.update_eq_self j y
  have near : {t : ℝ | line t∈a.critical q j} ∈ 𝓝 (y j) :=
    (ct.tendsto _).eventually (ly.symm ▸ mem_interior_iff_mem_nhds.mp hy)
  have emp:=interior_eq_empty_iff_dense_compl.mpr ((a.oriented hn q j y).dense_compl ℝ)
  exact (notMem_empty (y j)) (emp ▸ mem_interior_iff_mem_nhds.mpr near)

theorem Patch.sigma_output (q:I→ℝ) : IsSigmaCompact (a.output q) := by
  let D:=a.dom q
  letI : LocallyCompactSpace D := (a.op q).locallyCompactSpace
  let f:D→Space m:=fun x=>a.fn q Sum.inl x.1
  let h:D→Space n:=fun x=>a.fn q Sum.inr x.1
  have cf: Continuous f:=continuous_iff_continuousAt.mpr fun x=>
    ((joint_smooth _ _ _ _ (a.sm q x x.2)).continuousAt.comp continuous_subtype_val.continuousAt)
  have ch:Continuous h:=continuous_iff_continuousAt.mpr fun x=>
    ((joint_smooth _ _ _ _ (a.sm q x x.2)).continuousAt.comp continuous_subtype_val.continuousAt)
  have cl:IsClosed (f ⁻¹' ({0}:Set (Space m))):=isClosed_singleton.preimage cf
  have sig:=isSigmaCompact_univ.of_isClosed_subset cl (subset_univ _)
  have e:a.output q=h '' (f ⁻¹' {0}) := by
    ext z;constructor
    · rintro ⟨x,⟨hx,eq⟩,rfl⟩;exact ⟨⟨x,hx⟩,eq,rfl⟩
    rintro ⟨⟨x,hx⟩,eq,rfl⟩;exact ⟨x,⟨hx,eq⟩,rfl⟩
  rw [e];exact sig.image ch

theorem Patch.meagre (hn:0<N) (q:I→ℝ) (j:Fin n) : IsMeagre (a.critical q j) := by
  have thin:=a.thin hn q j
  by_cases hit:(a.critical q j).Nonempty
  · obtain ⟨z,x,⟨hx,red⟩,ez⟩:=hit
    have eq:a.critical q j=a.output q := by
      ext w;constructor
      · rintro ⟨t,ht,rfl⟩;exact ⟨t,ht.1,rfl⟩
      rintro ⟨t,ht,rfl⟩;exact ⟨t,⟨ht,(a.same_R hn q hx.1 ht.1 j).mp red⟩,rfl⟩
    obtain ⟨C,comp,cov⟩:=eq.symm ▸ a.sigma_output q
    rw [←cov];apply isMeagre_iUnion;intro k
    apply IsNowhereDense.isMeagre
    change interior (closure (C k))=∅
    rw [(comp k).isClosed.closure_eq]
    exact subset_empty_iff.mp (thin ▸ interior_mono (cov ▸ subset_iUnion C k))
  rw [not_nonempty_iff_eq_empty.mp hit];exact IsMeagre.empty

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
