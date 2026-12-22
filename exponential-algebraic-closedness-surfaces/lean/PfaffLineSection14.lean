module
public import PfaffCylinders14
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.SeparatedMap
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Line14
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] {f : Z→ℝ}
structure Lift (f : Z→ℝ) where
  dom : Set ℝ
  opened : IsOpen dom
  interval : dom.OrdConnected
  g : ℝ→Z
  cont : ContinuousOn g dom
  inv : ∀ t∈dom,f (g t)=t
def Joins (f : Z→ℝ) (x y : Z) := ∃L : Lift f,x∈L.g '' L.dom ∧ y∈L.g '' L.dom

theorem agree (hf : IsLocallyInjective f) (a b : Lift f) {x}
    (ax : x∈a.g '' a.dom) (bx : x∈b.g '' b.dom) : EqOn a.g b.g (a.dom∩b.dom) := by
  obtain ⟨u,hu,eu⟩ := ax
  obtain ⟨v,hv,ev⟩ := bx
  have e : u=v := (a.inv u hu).symm.trans ((congrArg f (eu.trans ev.symm)).trans (b.inv v hv))
  subst v
  have hi : (a.dom∩b.dom).OrdConnected := by
    letI := a.interval;letI := b.interval;infer_instance
  exact (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf (isPreconnected_iff_ordConnected.mpr hi)
    (a.cont.mono inter_subset_left) (b.cont.mono inter_subset_right)
    (fun t ht => (a.inv t ht.1).trans (b.inv t ht.2).symm) ⟨hu,hv⟩ (eu.trans ev.symm)

theorem merge (hf : IsLocallyInjective f) (a b : Lift f) {y}
    (ay : y∈a.g '' a.dom) (byy : y∈b.g '' b.dom) :
    ∃c : Lift f,a.g '' a.dom ⊆ c.g '' c.dom ∧ b.g '' b.dom ⊆ c.g '' c.dom := by
  classical
  let g (t : ℝ) := if t∈a.dom then a.g t else b.g t
  have eq := agree hf a b ay byy
  have left : EqOn g a.g a.dom := fun t ht=>by simp [g,ht]
  have right : EqOn g b.g b.dom := by
    intro t ht
    by_cases ha : t∈a.dom
    · simpa [g,ha] using eq ⟨ha,ht⟩
    simp [g,ha]
  have ins (L : Lift f) (h : y∈L.g '' L.dom) : f y∈L.dom := by
    obtain ⟨t,ht,rfl⟩ := h;simpa only [L.inv t ht] using ht
  let c : Lift f := {
    dom := a.dom ∪ b.dom
    opened := a.opened.union b.opened
    interval := (isPreconnected_iff_ordConnected.mpr a.interval |>.union (f y) (ins a ay) (ins b byy)
      (isPreconnected_iff_ordConnected.mpr b.interval)).ordConnected
    g := g
    cont := (continuousOn_union_iff_of_isOpen a.opened b.opened).mpr ⟨a.cont.congr left,b.cont.congr right⟩
    inv := by intro t ht;rcases ht with h|h
              · exact (congrArg f (left h)).trans (a.inv t h)
              exact (congrArg f (right h)).trans (b.inv t h) }
  refine ⟨c,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩;exact ⟨t,Or.inl ht,left ht⟩
  rintro _ ⟨t,ht,rfl⟩;exact ⟨t,Or.inr ht,right ht⟩

theorem joins_trans (hf : IsLocallyInjective f) {x y z} (h : Joins f x y) (k : Joins f y z) : Joins f x z := by
  obtain ⟨a,ax,ay⟩ := h;obtain ⟨b,byy,bz⟩ := k
  obtain ⟨c,left,right⟩ := merge hf a b ay byy
  exact ⟨c,left ax,right bz⟩
theorem joins_symm {x y} (h : Joins f x y) : Joins f y x := by
  obtain ⟨a,ax,ay⟩ := h;exact ⟨a,ay,ax⟩
theorem nearby (hf : IsLocalHomeomorph f) (x : Z) : ∀ᶠ y in 𝓝 x,Joins f x y := by
  obtain ⟨e,hx,rfl⟩ := hf x
  obtain ⟨a,d,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (e.open_target.mem_nhds (e.map_source hx))
  let l : Lift (⇑e) := {
    dom := Ioo a d, opened := isOpen_Ioo,interval := inferInstance, g := e.symm
    cont := e.continuousOn_symm.mono sub, inv := fun t ht=>e.right_inv (sub ht) }
  have ev : ∀ᶠ y in 𝓝 x,e y∈Ioo a d := (e.continuousAt hx).eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [ev,e.open_source.mem_nhds hx] with y hy ys
  exact ⟨l,⟨e x,ht,e.left_inv hx⟩,⟨e y,hy,e.left_inv ys⟩⟩
theorem clopen (hf : IsLocalHomeomorph f) (x : Z) : IsClopen {y | Joins f x y} := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y no
    filter_upwards [nearby hf y] with z hz
    exact fun bad=>no (joins_trans hf.isLocallyInjective bad (joins_symm hz))
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  filter_upwards [nearby hf y] with z hz
  exact joins_trans hf.isLocallyInjective hy hz

/-- A real-valued local coordinate on any Hausdorff space is one-to-one on
each connected piece. No global parametrization, properness, completeness,
finite critical values, or classification of one-manifolds is assumed. -/
theorem injective_on_connected (hf : IsLocalHomeomorph f) {D : Set Z} (hD : IsPreconnected D) :
    D.InjOn f := by
  intro x hx y hy eq
  have joined := hD.subset_isClopen (clopen hf x) ⟨x,hx,(nearby hf x).self_of_nhds⟩ hy
  obtain ⟨l,⟨t,ht,et⟩,⟨s,hs,es⟩⟩ := joined
  have e : t=s := (l.inv _ ht).symm.trans <| (congrArg f et).trans <| eq.trans <| (congrArg f es.symm).trans (l.inv _ hs)
  exact et.symm.trans (e ▸ es)

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Line14
end
