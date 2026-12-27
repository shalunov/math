import RefinementRecords1794

/-! Ground collection over the original edges followed by bounded separation
produces a set graph through the entire hereditary condition-pair name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {F : Obj.{u}}

set_option maxHeartbeats 2000000 in
theorem expanded_node (d : Ground V) (hc : C ∈ V) (hr : R ∈ V) (ha : a ∈ V)
    (hf : F ∈ V) (h : ∀ u ∈ a, Recorded C F u) :
    ∃ y ∈ V, Expanded C R F a y := by
  obtain ⟨T,ht,tr,tf⟩ := d.cover hf
  obtain ⟨Z,hz,dz⟩ := d.product ht hc
  let test (w : Obj.{u}) :=
    ∃ t ∈ w, ∃ z ∈ t, ∃ p ∈ C, w.Equiv (pairSet z p) ∧
    ∃ u ∈ a, ∃ v ∈ u, ∃ x ∈ v, ∃ q ∈ C, u.Equiv (pairSet x q) ∧ pairSet p q ∈ R ∧
      pairSet x z ∈ F
  have fm : Formula V test := by unfold test; ground_formula
  obtain ⟨y,hy,dy⟩ := d.sep hz _ fm
  refine ⟨_,hy,fun w hw => ((dy _).mp hw).2,?_⟩
  intro u hu v hv x hx q hq eu p hp le
  obtain ⟨_,_,x',_,_,_,e',w,hw,t,ht',z,hz',ew⟩ := h u hu
  have ex := (groundPair_inj (eu.symm.trans e')).1
  have xz := (PSet.Mem.congr_left (ew.trans (pairSet_congr ex.symm (.refl z)))).mp hw
  have zt := tr (tr (tr tf hw) ht') hz'
  obtain ⟨r,hr',hrz,_⟩ := both z p
  have test' : test (pairSet z p) :=
    ⟨r,hr',z,hrz,p,hp,.refl _,u,hu,v,hv,x,hx,q,hq,eu,le,xz⟩
  exact ⟨_,(dy _).mpr ⟨(dz _).mpr ⟨_,zt,_,hp,.refl _⟩,test'⟩,_,hr',_,hrz,.refl _,xz⟩

set_option maxHeartbeats 3000000 in
theorem expansion_record (d : Ground V) (c : Collection V) (hc : C ∈ V) (hr : R ∈ V)
    (ha : a ∈ V) (na : IsName C a) :
    ∃ F ∈ V, Record C R F ∧ Reaches F a := by
  induction a using PSet.mem_wf.transGen.induction with
  | h a ih =>
    have fm : Formula V (fun t : Obj.{u} × Obj.{u} =>
        Record C R t.2 ∧ Recorded C t.2 t.1) := by
      unfold Record Expanded Recorded Reaches
      ground_formula
    have ex (u) (hu : u ∈ a) : ∃ F ∈ V, Record C R F ∧ Recorded C F u := by
      obtain ⟨x,nx,q,hq,e'⟩ := children na hu
      have m := (PSet.Mem.congr_left e').mp hu
      obtain ⟨F,hf,r,w⟩ := ih _ (pair_lt m) (pair_down d.trans ha m) nx
      obtain ⟨_,ht,hx,_⟩ := both x q
      exact ⟨_,hf,r,_,(PSet.Mem.congr_right e').mpr ht,_,hx,_,hq,e',w⟩
    obtain ⟨B',hb,h,h'⟩ := c ha (fun u F => Record C R F ∧ Recorded C F u) fm ex
    obtain ⟨F,hf,m,sub⟩ := Record.join d hb
      (fun y hy => by obtain ⟨_,_,u,_⟩ := h' _ hy; exact u)
    have hF (u) (hu : u ∈ a) : Recorded C F u := by
      obtain ⟨f,hf',_,_,hv,_,hx,_,hq,eq,w,hw,t⟩ := h _ hu
      exact ⟨_,hv,_,hx,_,hq,eq,w,PSet.subset_iff.mp (sub _ hf') hw,t⟩
    obtain ⟨y,hy,s⟩ := expanded_node d hc hr ha hf hF
    exact m.add d hf ha hy s

end IU1794.Extension.Internal.Ordinary.Total
end
