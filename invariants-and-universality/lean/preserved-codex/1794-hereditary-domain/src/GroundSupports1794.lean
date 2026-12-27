import ExtensionSelection1794

/-! Read a new subset of any old set from an old set of condition pairs.
Also build the generic itself as an ordinary hereditary name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

namespace Context
variable (l : Context V C R g e k)
include l

theorem checks (c : Collection V) (ha : a ∈ V) :
    ∃ F ∈ V, Certificate C F ∧ ∀ x ∈ a, ∃ y, pairSet x y ∈ F := by
  obtain ⟨F,hf,m,w,hw,_,_,y,_,ew⟩ := check_graph l.d c l.c ha
  have hn := m.node ((PSet.Mem.congr_left ew).mp hw)
  obtain ⟨p,hp⟩ := l.gen.2.1
  refine ⟨_,hf,m,fun x hx => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,e'⟩ := hn.2 x hx _ (PSet.subset_iff.mp l.gen.1 hp)
  exact ⟨_,e'⟩

theorem generic_mem (c : Collection V) : g ∈ byNames V C g := by
  obtain ⟨F,hf,m,h⟩ := l.checks c l.c
  obtain ⟨T,ht,tr,tf⟩ := l.d.cover hf
  have hc := l.c
  obtain ⟨Z,hz,prod⟩ := l.d.product ht hc
  have fm : Formula V (fun z : Obj.{u} =>
      ∃ y ∈ T, ∃ p ∈ C, z.Equiv (pairSet y p) ∧ pairSet p y ∈ F) := by ground_formula
  obtain ⟨b,hb,db⟩ := l.d.sep hz _ fm
  refine in_extension.mpr ⟨b,hb,intro_name ?_,PSet.Mem.ext fun x => ?_⟩
  · intro z hz'
    obtain ⟨_,_,_,hp,e',j⟩ := ((db _).mp hz').2
    exact ⟨_,(m.interprets l.gen j).1,_,hp,e'⟩
  rw [eval_edge]
  constructor
  · intro hx
    have hx' := PSet.subset_iff.mp l.gen.1 hx
    obtain ⟨y,hy⟩ := h _ hx'
    obtain ⟨_,hu,_,hy'⟩ := both x y
    have yt := tr (tr (tr tf hy) hu) hy'
    exact ⟨y,x,hx',hx,(db _).mpr ⟨(prod _).mpr ⟨_,yt,_,hx',.refl _⟩,
      _,yt,_,hx',.refl _,hy⟩,(m.interprets l.gen hy).2.symm⟩
  · rintro ⟨y,p,_,hp,he,ex⟩
    obtain ⟨_,_,_,_,ew,j⟩ := ((db _).mp he).2
    obtain ⟨ey,ep⟩ := groundPair_inj ew
    exact (PSet.Mem.congr_left (((ex.trans (eval_congr _ _ ey)).trans
      (m.interprets l.gen j).2).trans ep.symm)).mpr hp

set_option maxHeartbeats 1200000 in
theorem capture (c : Collection V) (ha : a ∈ V) {D : Obj.{u}} (hd : D ∈ V)
    (cart : Cartesian a C D) (hz : z ∈ byNames V C g) :
    ∃ t ∈ V, t ⊆ D ∧ ∀ x ∈ a, x ∈ z ↔ ∃ p ∈ g, pairSet x p ∈ t := by
  obtain ⟨b,hb,nb,eb⟩ := in_extension.mp hz
  obtain ⟨F,hf,m,h⟩ := l.checks c ha
  obtain ⟨T,S,L,tf,tb⟩ := l.bound hf hb
  have hc := l.c
  have hr := l.r
  have ht := L.t
  have hs := L.s
  have fm : Formula V (fun w : Obj.{u} => ∃ x ∈ a, ∃ p ∈ C, w.Equiv (pairSet x p) ∧
      ∃ y ∈ T, pairSet x y ∈ F ∧ Possible T C R S y b p) := by
    unfold Possible Rel tag3
    ground_formula
  obtain ⟨t,ht',dt⟩ := l.d.sep hd _ fm
  refine ⟨_,ht',PSet.subset_iff.mpr fun w hw => ((dt w).mp hw).1,fun x hx => ?_⟩
  rw [PSet.Mem.congr_right eb]
  constructor
  · intro he
    obtain ⟨y,hy⟩ := h _ hx
    obtain ⟨_,hu,_,hy'⟩ := both x y
    have yt := L.tr (L.tr (L.tr tf hy) hu) hy'
    obtain ⟨ny,ey⟩ := m.interprets l.gen hy
    obtain ⟨p,hp,f⟩ := (L.member yt ny tb nb).mp ((PSet.Mem.congr_left ey).mpr he)
    have pc := l.o.inside p
    exact ⟨_,hp,(dt _).mpr ⟨(cart _).mpr ⟨_,hx,_,pc,.refl _⟩,
      _,hx,_,pc,.refl _,_,yt,hy,f⟩⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨u,_,q,hq,ew,y,yt,hy,f⟩ := ((dt _).mp he).2
    obtain ⟨ex,ep⟩ := groundPair_inj ew
    obtain ⟨r,er⟩ := (l.o.carrier _).mp hq
    obtain ⟨ny,ey⟩ := m.interprets l.gen hy
    exact (PSet.Mem.congr_left (ex.trans ey.symm)).mpr ((L.member yt ny tb nb).mpr
      ⟨r,(PSet.Mem.congr_left (ep.trans er)).mp hp,Possible.condition er f⟩)

end Context

end IU1794.Extension.Internal.Ordinary.Total
end
