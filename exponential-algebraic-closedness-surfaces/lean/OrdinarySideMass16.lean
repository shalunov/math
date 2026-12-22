module
public import OrdinaryFourSamples16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)}
def SimpleAlong (H:Finset (Cut d))(o u:WeightCone d):Prop:=∀f∈H,f o=0→f u≠0
def Stable (L:Layout W d) (o u:WeightCone d) (c:Branch d n→ℕ):Prop:=
  ∀ᶠt:ℝ in 𝓝[>] 0,Set.InjOn (fun f:Branch d n=>f (slide o u t)) L.jets ∧
  ∀U,Matching L.h (slide o u t) U→∀j∈L.jets,c j=hits U (j (slide o u t))
theorem ray_orders (H:Finset (Cut d))(o u:WeightCone d)(trans:SimpleAlong H o u):
    ∃ε:ℝ,0<ε ∧ ∀a∈Ioo 0 ε,regular H (slide o u a) ∧ ∀b∈Ioo 0 ε,together H (slide o u a) (slide o u b):=by
  let sg:=fun f:Cut d=>f o<0 ∨ (f o=0 ∧ f u<0)
  have each (f)(hf:f∈H):∀ᶠt:ℝ in 𝓝[>] 0,f (slide o u t)≠0 ∧ (f (slide o u t)≤0 ↔ sg f):=by
    have eq (t):f (slide o u t)=f o+t*f u:=by simp [slide]
    have ct:Continuous (fun t:ℝ=>f o+t*f u):=by fun_prop
    have lim:Tendsto (fun t:ℝ=>f o+t*f u) (𝓝[>] 0) (𝓝 (f o)):=by simpa using (ct.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    rcases lt_trichotomy (f o) 0 with lt|eq0|gt
    · filter_upwards [lim.eventually_lt_const lt] with t neg;rw [eq];exact ⟨neg.ne,iff_of_true neg.le (Or.inl lt)⟩
    · filter_upwards [self_mem_nhdsWithin] with t (tp:0<t)
      rcases lt_or_gt_of_ne (trans f hf eq0) with l|g
      · rw [eq,eq0,zero_add];have p:=mul_neg_of_pos_of_neg tp l;exact ⟨p.ne,iff_of_true p.le (Or.inr ⟨eq0,l⟩)⟩
      rw [eq,eq0,zero_add];have p:=mul_pos tp g
      exact ⟨p.ne',iff_of_false p.not_ge (by simp [sg,eq0,g.not_gt])⟩
    filter_upwards [lim.eventually_const_lt gt] with t pos;rw [eq];exact ⟨pos.ne',iff_of_false pos.not_ge (by simp [sg,gt.not_gt,gt.ne'])⟩
  obtain ⟨ε,ep,all⟩:=(nhdsGT_basis (0:ℝ)).mem_iff.mp (H.eventually_all.mpr each)
  exact ⟨ε,ep,fun a ha=>⟨fun f hf=>(all ha f hf).1,fun b hb f hf=>(all ha f hf).2.trans (all hb f hf).2.symm⟩⟩

theorem stable_sides (m:Model W e) (L:Layout W d)(ih:Fin d):
    ∃H:Finset (Cut d),0∉H ∧ ∀o u:WeightCone d,mobile o u→SimpleAlong H o u→
       ∃c:Branch d n→ℕ,Stable L o u c:=by
  obtain ⟨H,hz,inj,same⟩:=mass_arrangement L
  refine ⟨H,hz,fun o u move trans=>?_⟩
  obtain ⟨ε,ep,reg⟩:=ray_orders H o u trans
  obtain ⟨t,tp,tε,good⟩:=generic_times o u move ε ep
  have gen:slide o u t∈genericRates d:=by simpa using good 1 (by decide)
  obtain ⟨U,ok⟩:=matching_exists m L.pos ih L.h L.C L.cp L.proper _ gen
  refine ⟨fun j=>hits U (j (slide o u t)),(nhdsGT_basis (0:ℝ)).mem_iff.mpr ⟨ε,ep,?_⟩⟩
  intro b hb;refine ⟨inj _ (reg b hb).1,fun V hV=>?_⟩
  exact same _ _ (reg t ⟨tp,tε⟩).1 (reg b hb).1 ((reg t ⟨tp,tε⟩).2 b hb) U V ok hV
end EAC.ResultI.StrictCone.Newton16
end
