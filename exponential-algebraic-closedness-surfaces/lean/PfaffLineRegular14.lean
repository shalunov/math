module
public import PfaffLineSection14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Line14
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] {f : Z→ℝ} {n : ℕ}
def LocalLift (f : Z→ℝ) := ∀x : Z,∃L:Lift f,L.g '' L.dom ∈ 𝓝 x

theorem injective_of_lifts (h : LocalLift f) {D : Set Z} (hd : IsPreconnected D) : D.InjOn f := by
  have inj : IsLocallyInjective f := isLocallyInjective_iff_nhds.mpr (fun x=>by
    obtain ⟨L,hl⟩ := h x
    refine ⟨_,hl,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact congrArg L.g ((L.inv u hu).symm.trans (he.trans (L.inv v hv))))
  have near (x : Z) : ∀ᶠ y in 𝓝 x,Joins f x y := by
    obtain ⟨L,hl⟩ := h x;filter_upwards [hl] with y hy
    exact ⟨L,mem_of_mem_nhds hl,hy⟩
  have cl (x : Z) : IsClopen {y|Joins f x y} := by
    constructor
    · apply isOpen_compl_iff.mp;apply isOpen_iff_mem_nhds.mpr
      intro y no;filter_upwards [near y] with z hz
      exact fun bad=>no (joins_trans inj bad (joins_symm hz))
    apply isOpen_iff_mem_nhds.mpr
    intro y hy;filter_upwards [near y] with z hz
    exact joins_trans inj hy hz
  intro x hx y hy eq
  obtain ⟨l,⟨t,ht,et⟩,⟨s,hs,es⟩⟩ := hd.subset_isClopen (cl x) ⟨x,hx,(near x).self_of_nhds⟩ hy
  have e : t=s := (l.inv _ ht).symm.trans <| (congrArg f et).trans <| eq.trans <| (congrArg f es.symm).trans (l.inv _ hs)
  exact et.symm.trans (e ▸ es)

def axisSet (G : Space (n+1)→Space (n+1)) (V : Set (Space (n+1))) :=
  {z∈V|∀i:Fin n,G z i.succ=0}
def line (t : ℝ) : Space (n+1) := Local.put t 0
theorem line_cont : Continuous (line (n:=n)) := by
  apply continuous_pi;intro i;cases i using Fin.cases with
  | zero => exact continuous_id
  | succ i => exact continuous_const
theorem expand_axis {G : Space (n+1)→Space (n+1)} {V} (x:axisSet G V) :
    line (G x 0)=G x := by
  funext i;cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (x.property.2 i).symm

/-- A local inverse for the full ambient Jacobian actually supplies source
charts of the level curve, over the first coordinate, on a relatively open
piece. No o-minimality or previously available curve chart is assumed. -/
theorem level_locallift {G : Space (n+1)→Space (n+1)} {V : Set (Space (n+1))}
    (vo : IsOpen V) (hs : ∀z∈V, ContDiffAt ℝ 1 G z)
    (jac : ∀z∈V,Function.Injective (fderiv ℝ G z)) :
    LocalLift (fun z : axisSet G V=>G z 0) := by
  classical
  intro z
  have reg := hs z z.property.1
  obtain ⟨g,gd,left,right⟩ := Uniform.Trace14.inverse_finite (N:=1) (by decide) reg (jac z z.property.1)
  let t := G z 0
  let w := fun s:ℝ=>g (line s)
  have e : line t=G z := expand_axis z
  have hei : w t=z := by change g (line t)=z;rw [e];exact left.self_of_nhds
  have nh : ∀ᶠ s in 𝓝 t, w s∈axisSet G V ∧ G (w s)=line s ∧ ContinuousAt w s := by
    have lineAt : Tendsto (line (n:=n)) (𝓝 t) (𝓝 (G z)) := e ▸ line_cont.continuousAt
    have wc : ContinuousAt w t := (show ContinuousAt g (line t) from e.symm ▸ gd.continuousAt).comp line_cont.continuousAt
    have gd' : ∀ᶠ u in 𝓝 (G z),ContinuousAt g u := gd.eventually (by simp) |>.mono (fun _ h=>h.continuousAt)
    filter_upwards [wc.eventually (vo.mem_nhds (hei.symm ▸ z.property.1)),lineAt.eventually right,lineAt.eventually gd'] with s hs hr gr
    exact ⟨⟨hs,fun i=>congrFun hr i.succ⟩,hr,gr.comp line_cont.continuousAt⟩
  obtain ⟨a,d,ht,D⟩ := mem_nhds_iff_exists_Ioo_subset.mp nh
  let l (u:ℝ) : axisSet G V := if h:u∈Ioo a d then ⟨w u,(D h).1⟩ else z
  have hval {u} (hu:u∈Ioo a d) : (l u).val=w u := by dsimp only [l];rw [dite_eq_left hu]
  let L : Lift (fun z:axisSet G V=>G z 0) := {
    dom := Ioo a d, opened := isOpen_Ioo, interval := inferInstance, g := l
    cont := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      apply ContinuousOn.congr (f:=w) (fun s hs=>(D hs).2.2.continuousWithinAt)
      exact fun _ hu=>hval hu
    inv := fun u hu=>by rw [hval hu];exact congrFun (D hu).2.1 0 }
  refine ⟨L,?_⟩
  have cont : ContinuousAt (fun p:axisSet G V => G p 0) z :=
    (continuous_apply (0:Fin (n+1))).continuousAt.comp (reg.continuousAt.comp continuous_subtype_val.continuousAt)
  filter_upwards [cont.eventually (isOpen_Ioo.mem_nhds ht),continuous_subtype_val.continuousAt.eventually left] with y hy ey
  refine ⟨G y 0,hy,Subtype.ext ?_⟩
  change (l (G y 0)).val=y.val
  rw [hval hy]
  change g (line (G y 0))=y.val
  rw [expand_axis];exact ey

theorem level_inj {G : Space (n+1)→Space (n+1)} {V : Set (Space (n+1))} (vo : IsOpen V)
    (hs : ∀z∈V, ContDiffAt ℝ 1 G z) (jac : ∀z∈V,Function.Injective (fderiv ℝ G z))
    {D : Set (Space (n+1))} (connected : IsPreconnected D) (sub : D⊆axisSet G V) :
    D.InjOn (fun z=>G z 0) := by
  let lift : D → axisSet G V := fun z=>⟨z.val,sub z.property⟩
  have C : IsPreconnected (range lift) := by
    have c : Continuous lift := continuous_subtype_val.subtype_mk _
    letI := isPreconnected_iff_preconnectedSpace.mp connected
    exact isPreconnected_range c
  intro x hx y hy h
  exact congrArg Subtype.val ((injective_of_lifts (level_locallift vo hs jac) C)
    (show lift ⟨x,hx⟩∈range lift from mem_range_self _) (show lift ⟨y,hy⟩∈range lift from mem_range_self _) h)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Line14
end
