import IUFullNameProducer1794

/-! Bounded relations in the same ground, with explicit extensionality. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def Binary (V : Obj.{u}) (f : Obj.{u} → Obj.{u} → Prop) :=
  Formula V (fun t : (Obj.{u} × Obj.{u}) × Obj.{u} => f t.1.2 t.2)

def Compatible (f : Obj.{u} → Obj.{u} → Prop) :=
  ∀ ⦃x y z w : Obj.{u}⦄, x.Equiv z → y.Equiv w → f x y → f z w

theorem Ground.relation (d : Ground V) (ha : a ∈ V) (hb : b ∈ V)
    (f : Obj.{u} → Obj.{u} → Prop) (fm : Binary V f) (ext : Compatible f) :
    ∃ F ∈ V, (∀ z ∈ F, ∃ x ∈ a, ∃ y ∈ b, z.Equiv (pairSet x y)) ∧
      ∀ x ∈ a, ∀ y ∈ b, pairSet x y ∈ F ↔ f x y := by
  obtain ⟨D,hD,c⟩ := d.product ha hb
  have form : Formula V (fun z : Obj.{u} => ∃ x ∈ a, ∃ y ∈ b, z.Equiv (pairSet x y) ∧
      f x y) := .some (.param ha) (.some (.param hb)
      (.conj (.eq (.lift (.lift .root)) (.pair (.lift .here) .here)) fm))
  obtain ⟨F,hF,m⟩ := d.sep hD _ form
  refine ⟨_,hF,fun z hz => (c _).mp ((m _).mp hz).1,fun x hx y hy => ?_⟩
  constructor
  · intro he
    obtain ⟨_,_,_,_,e',t⟩ := ((m _).mp he).2
    obtain ⟨ex,ey⟩ := groundPair_inj e'.symm
    exact ext ex ey t
  · exact fun h => (m _).mpr ⟨(c _).mpr ⟨_,hx,_,hy,.refl _⟩,_,hx,_,hy,.refl _,h⟩

theorem Ground.map_bound (d : Ground V) (ha : a ∈ V) (hb : b ∈ V)
    (f : Obj.{u} → Obj.{u} → Prop) (fm : Binary V f) (ext : Compatible f)
    (uniq : ∀ x ∈ a, ∀ y ∈ b, ∀ z ∈ b, f x y → f x z → y.Equiv z)
    (sur : ∀ y ∈ b, ∃ x ∈ a, f x y) : SetAtMost V b a := by
  obtain ⟨_,hF,_,m⟩ := d.relation ha hb _ fm ext
  refine ⟨_,hF,fun x hx y hy z hz i j =>
    uniq x hx y hy z hz ((m _ hx _ hy).mp i) ((m _ hx _ hz).mp j),fun y hy => ?_⟩
  obtain ⟨_,hx,i⟩ := sur _ hy
  exact ⟨_,hx,(m _ hx _ hy).mpr i⟩

theorem Ground.compose (d : Ground V) (ha : a ∈ V) (hb : b ∈ V) (hc : C ∈ V)
    (ab : SetAtMost V a b) (bc : SetAtMost V b C) : SetAtMost V a C := by
  obtain ⟨f,hf,u,v⟩ := ab
  obtain ⟨h,hh,u',v'⟩ := bc
  apply d.map_bound hc ha (fun x y => ∃ t ∈ b, pairSet x t ∈ h ∧ pairSet t y ∈ f)
  · unfold Binary; ground_formula
  · rintro x y z w ex ey ⟨_,ht,h₁,h₂⟩
    exact ⟨_,ht,(PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mp h₁,
      (PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mp h₂⟩
  · rintro x hx y hy z hz ⟨_,ht,h₁,h₂⟩ ⟨_,hs,h₃,h₄⟩
    exact u _ ht _ hy _ hz h₂ ((PSet.Mem.congr_left
      (pairSet_congr (u' _ hx _ ht _ hs h₁ h₃) (.refl _))).mpr h₄)
  · intro y hy
    obtain ⟨_,ht,he⟩ := v _ hy
    obtain ⟨_,hx,h⟩ := v' _ ht
    exact ⟨_,hx,_,ht,h,he⟩

theorem Ground.inclusion (d : Ground V) (ha : a ∈ V) (hb : b ∈ V) (sub : a ⊆ b) :
    SetAtMost V a b :=
  d.map_bound hb ha PSet.Equiv (by unfold Binary; ground_formula)
    (fun _ _ _ _ e f h => e.symm.trans (h.trans f))
    (fun _ _ _ _ _ _ e f => e.symm.trans f)
    (fun _ h => ⟨_,PSet.subset_iff.mp sub h,.refl _⟩)

end IU1794.Extension.Internal.Ordinary.Total
end
