import CheckCertificates1794

/-! All old sets, in particular the actual old ordinals and axes, have
hereditary names in the very same ground. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

theorem make_node (d : Ground V) (hc : C ∈ V) (ha : a ∈ V)
    {F : Obj.{u}} (hf : F ∈ V) (h : ∀ x ∈ a, Reaches F x) :
    ∃ y ∈ V, Node C F a y := by
  obtain ⟨B,hb,db⟩ := d.union hf
  obtain ⟨D,hd,dd⟩ := d.union hb
  obtain ⟨Z,hz,dz⟩ := d.product hd hc
  let test (w : Obj.{u}) :=
    ∃ t ∈ w, ∃ z ∈ t, ∃ p ∈ C, w.Equiv (pairSet z p) ∧ ∃ x ∈ a, pairSet x z ∈ F
  have fm : Formula V test := by unfold test; ground_formula
  obtain ⟨y,hy,dy⟩ := d.sep hz _ fm
  refine ⟨_,hy,fun w hw => ((dy _).mp hw).2,?_⟩
  intro x hx p hp
  obtain ⟨w,hw,t,ht,z,hz',e⟩ := h x hx
  have hzd := (dd _).mpr ⟨_,(db _).mpr ⟨_,hw,ht⟩,hz'⟩
  obtain ⟨r,hr,hrz,_⟩ := both z p
  have h' : test (pairSet z p) := ⟨r,hr,z,hrz,p,hp,.refl _,x,hx,(PSet.Mem.congr_left e).mp hw⟩
  exact ⟨_,(dy _).mpr ⟨(dz _).mpr ⟨_,hzd,_,hp,.refl _⟩,h'⟩,_,hr,_,hrz,.refl _,
    (PSet.Mem.congr_left e).mp hw⟩

set_option maxHeartbeats 1200000 in
theorem check_graph (d : Ground V) (c : Collection V) (hc : C ∈ V) (ha : a ∈ V) :
    ∃ F ∈ V, Certificate C F ∧ Reaches F a := by
  induction a using PSet.mem_wf.induction with
  | h a ih =>
    have fm : Formula V (fun t : Obj.{u} × Obj.{u} => Certificate C t.2 ∧ Reaches t.2 t.1) := by
      unfold Certificate Node Reaches
      ground_formula
    obtain ⟨B,hb,h,h'⟩ := c ha (fun x F => Certificate C F ∧ Reaches F x) fm
      (fun x hx => ih x hx (d.trans ha hx))
    obtain ⟨F,hf,m,sub⟩ := Certificate.join d hb
      (fun y hy => by obtain ⟨_,_,u,_⟩ := h' _ hy; exact u)
    have hF (x) (hx : x ∈ a) : Reaches F x := by
      obtain ⟨f,hf',_,w,hw,u⟩ := h _ hx
      exact ⟨w,PSet.subset_iff.mp (sub _ hf') hw,u⟩
    obtain ⟨y,hy,s⟩ := make_node d hc ha hf hF
    exact m.add d hf ha hy s

theorem old_included (d : Ground V) (c : Collection V) (hc : C ∈ V) (hg : SetGeneric V C R g) :
    V ⊆ byNames V C g := by
  apply PSet.subset_iff.mpr
  intro a ha
  obtain ⟨F,hf,m,w,hw,_,_,y,_,e⟩ := check_graph d c hc ha
  have he := (PSet.Mem.congr_left e).mp hw
  obtain ⟨ny,ey⟩ := m.interprets hg he
  obtain ⟨_,ht,_,hy⟩ := both a y
  exact in_extension.mpr ⟨y,d.trans (d.trans (d.trans hf he) ht) hy,ny,ey.symm⟩

end IU1794.Extension.Internal.Ordinary.Total
end
