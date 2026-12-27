import AllNameTruth1794

/-! A bounded set of refinements of a name, and the ground operation
of keeping just the members passing a test in the selected extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {T S D : Obj.{u}}

theorem Possible.move {p : Obj.{u}} (h : Possible T C R S a b p)
    {a' b' : Obj.{u}} (ea : a.Equiv a') (eb : b.Equiv b') :
    Possible T C R S a' b' p := by
  obtain ⟨y,hy,w,hw,he,hl,hr⟩ := h
  exact ⟨_,hy,_,hw,(PSet.Mem.congr_right eb).mp he,hl,hr.move ea (.refl _) (.refl _)⟩

theorem Bound.member (l : Bound V C R g e k T S) (ha : a ∈ T) (na : IsName C a)
    (hb : b ∈ T) (nb : IsName C b) :
    evalAt C g a ∈ evalAt C g b ↔ ∃ p, k p ∈ g ∧ Possible T C R S a b (k p) := by
  have ea := pack_tree l.o l.ref na
  have eb := pack_tree l.o l.ref nb
  have f := l.possible (principal_tree _ _ _) (principal_tree _ _ _)
    ((PSet.Mem.congr_left ea).mpr ha) ((PSet.Mem.congr_left eb).mpr hb)
  rw [← (l.set_atoms (l.d.trans l.t ha) na (l.d.trans l.t hb) nb).2,
    l.witness (principal_tree _ _ _) (principal_tree _ _ _)
    ((PSet.Mem.congr_left ea).mpr ha) ((PSet.Mem.congr_left eb).mpr hb)]
  constructor
  · rintro ⟨j,hj,he⟩
    obtain ⟨p,hp,h⟩ := (l.hit_inf _ _).mpr ⟨hj,he⟩
    exact ⟨_,hp,((f p).mpr ⟨j,h.trans inf_le_left,h.trans inf_le_right⟩).move ea eb⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨j,hj,he⟩ := (f p).mp (h.move ea.symm eb.symm)
    exact ⟨j,⟨p,hp,hj⟩,⟨p,hp,he⟩⟩

def Refines (C R a x p : Obj.{u}) :=
  ∃ v ∈ C, pairSet x v ∈ a ∧ pairSet p v ∈ R

structure Spread (C R a D : Obj.{u}) : Prop where
  sound : ∀ z ∈ D, ∃ x, ∃ p ∈ C, z.Equiv (pairSet x p) ∧ Refines C R a x p
  complete : ∀ x, ∀ p ∈ C, Refines C R a x p → pairSet x p ∈ D

namespace Context
variable (l : Context V C R g e k)
include l

theorem spread (ha : a ∈ V) : ∃ D ∈ V, Spread C R a D := by
  obtain ⟨T,ht,tr,h⟩ := l.d.cover ha
  obtain ⟨A,hA,pa⟩ := l.d.product ht l.c
  have hc := l.c
  have hr := l.r
  have fm : Formula V (fun z : Obj.{u} => ∃ x ∈ T, ∃ p ∈ C, z.Equiv (pairSet x p) ∧
      Refines C R a x p) := by
    unfold Refines
    ground_formula
  obtain ⟨D,hd,f⟩ := l.d.sep hA _ fm
  refine ⟨D,hd,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,u⟩ := ((f _).mp hz).2
    exact ⟨_,u⟩
  · intro x p hp hr'
    obtain ⟨v,hv,he,hp'⟩ := hr'
    have hx := pair_down tr h he
    exact (f _).mpr ⟨(pa _).mpr ⟨_,hx,_,hp,.refl _⟩,_,hx,_,hp,.refl _,v,hv,he,hp'⟩

omit l in
theorem sub_name (sp : Spread C R a D) (na : IsName C a) (sub : b ⊆ D) : IsName C b := by
  apply intro_name
  intro z hz
  obtain ⟨x,p,hp,ez,_,_,hx,_⟩ := sp.sound z (PSet.subset_iff.mp sub hz)
  exact ⟨x,child na hx,_,hp,ez⟩

theorem sub_value (sp : Spread C R a D) (sub : b ⊆ D) : evalAt C g b ⊆ evalAt C g a := by
  apply PSet.subset_iff.mpr
  intro z hz
  obtain ⟨x,p,_,hg,he,ez⟩ := (eval_edge _ _ _ _).mp hz
  obtain ⟨y,q,_,ep,v,hv,hy,hq⟩ := sp.sound _ (PSet.subset_iff.mp sub he)
  obtain ⟨ex,eq⟩ := groundPair_inj ep
  exact (eval_edge _ _ _ _).mpr ⟨_,_,hv,l.gen.2.2.1 _
    ((PSet.Mem.congr_left eq).mp hg) _ hv hq,hy,ez.trans (eval_congr _ _ ex)⟩

theorem keep (na : IsName C a) (hd : D ∈ V) (sp : Spread C R a D)
    {T : Obj.{u}} (tr : Trans T) (hat : a ∈ T)
    (f : Obj.{u} → Prop) (test : Obj.{u} → Obj.{u} → Prop)
    (fm : Formula V (fun z : Obj.{u} => ∃ x ∈ T, ∃ p ∈ C, z.Equiv (pairSet x p) ∧
      ∃ q ∈ C, pairSet p q ∈ R ∧ test x q))
    (stable : ∀ x p q : Obj.{u}, p.Equiv q → test x p → test x q)
    (ok : ∀ x ∈ T, IsName C x → (f (evalAt C g x) ↔ ∃ q, k q ∈ g ∧ test x (k q)))
    (ext : ∀ x y : Obj.{u}, x.Equiv y → f x → f y) :
    ∃ b ∈ V, b ⊆ D ∧ ∀ z, z ∈ evalAt C g b ↔ z ∈ evalAt C g a ∧ f z := by
  obtain ⟨b,hb,h⟩ := l.d.sep hd _ fm
  have sub : b ⊆ D := PSet.subset_iff.mpr fun z hz => ((h _).mp hz).1
  refine ⟨b,hb,sub,fun z => ?_⟩
  constructor
  · intro hz
    refine ⟨PSet.subset_iff.mp (l.sub_value sp sub) hz,?_⟩
    obtain ⟨x,p,_,hg,he,ez⟩ := (eval_edge _ _ _ _).mp hz
    obtain ⟨y,hy,s,_,ep,q,hq,le,hyq⟩ := ((h _).mp he).2
    obtain ⟨ex,es⟩ := groundPair_inj ep
    have hqg := l.gen.2.2.1 _ ((PSet.Mem.congr_left es).mp hg) _ hq le
    have ny := name_congr ex (child (sub_name sp na sub) he)
    have aux : ∃ q, k q ∈ g ∧ test y (k q) := by
      obtain ⟨u,eu⟩ := (l.o.carrier _).mp hq
      exact ⟨u,(PSet.Mem.congr_left eu).mp hqg,stable _ _ _ eu hyq⟩
    exact ext _ _ (ez.trans (eval_congr _ _ ex)).symm ((ok _ hy ny).mpr aux)
  · rintro ⟨hz,hf⟩
    obtain ⟨x,p,hp,hg,he,ez⟩ := (eval_edge _ _ _ _).mp hz
    have hx := pair_down tr hat he
    obtain ⟨q,hq,hf'⟩ := (ok _ hx (child na he)).mp (ext _ _ ez hf)
    obtain ⟨v,ev⟩ := (l.o.carrier _).mp hp
    obtain ⟨s,hs,hsv,hsq⟩ := l.directed ((PSet.Mem.congr_left ev).mp hg) hq
    have hsp := (PSet.Mem.congr_left (pairSet_congr (.refl _) ev)).mpr
      ((l.o.order _ _).mpr hsv)
    exact (eval_edge _ _ _ _).mpr ⟨x,_,l.o.inside s,hs,(h _).mpr
      ⟨sp.complete _ _ (l.o.inside _) ⟨_,hp,he,hsp⟩,x,hx,_,l.o.inside _,.refl _,
        _,l.o.inside _,(l.o.order _ _).mpr hsq,hf'⟩,ez⟩

end Context
end IU1794.Extension.Internal.Ordinary.Total
end
