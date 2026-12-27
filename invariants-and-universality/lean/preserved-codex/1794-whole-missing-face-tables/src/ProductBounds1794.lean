import TwoColors1794

/-! Covers of ground products and adjoining one element to an infinite
square. Each comparison is witnessed by an actual graph in V. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A B L U : Obj.{u}}

theorem Ground.cart_le (d : Ground V) (ha : a ∈ V) (hb : b ∈ V)
    (hu : U ∈ V) (hw : W ∈ V) (hs : S ∈ V) (ht : T ∈ V)
    (s : Cartesian a b S) (t : Cartesian U W T)
    (le : SetAtMost V a U) (le' : SetAtMost V b W) : SetAtMost V S T := by
  obtain ⟨F,hf,u,v⟩ := le
  obtain ⟨H,hh,m,n⟩ := le'
  let f (x y : Obj.{u}) := ∃ i ∈ U, ∃ j ∈ W, ∃ p ∈ a, ∃ q ∈ b,
    x.Equiv (pairSet i j) ∧ y.Equiv (pairSet p q) ∧ pairSet i p ∈ F ∧ pairSet j q ∈ H
  apply d.map_bound ht hs f
  · unfold Binary f; ground_formula
  · rintro x y z w ex ey ⟨_,hi,_,hj,_,hp,_,hq,e₁,e₂,r⟩
    exact ⟨_,hi,_,hj,_,hp,_,hq,ex.symm.trans e₁,ey.symm.trans e₂,r⟩
  · rintro x _ y _ z _ ⟨_,hi,_,hj,_,hp,_,hq,e₁,e₂,r,t⟩ ⟨_,_,_,_,_,hs',_,ht',e₃,e₄,r',t'⟩
    obtain ⟨ei,ej⟩ := groundPair_inj (e₁.symm.trans e₃)
    have ep := u _ hi _ hp _ hs' r ((PSet.Mem.congr_left (pairSet_congr ei (.refl _))).mpr r')
    have eq := m _ hj _ hq _ ht' t ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mpr t')
    exact e₂.trans ((pairSet_congr ep eq).trans e₄.symm)
  · intro y hy
    obtain ⟨_,hp,_,hq,ey⟩ := (s _).mp hy
    obtain ⟨_,hi,r⟩ := v _ hp
    obtain ⟨_,hj,r'⟩ := n _ hq
    exact ⟨_,(t _).mpr ⟨_,hi,_,hj,.refl _⟩,_,hi,_,hj,_,hp,_,hq,.refl _,ey,r,r'⟩

def Squared (V K : Obj.{u}) := ∃ S ∈ V, Cartesian K K S ∧ SetAtMost V S K

theorem Ground.square_le (d : Ground V) (hu : U ∈ V) (h : Squared V U)
    (ha : a ∈ V) (hb : b ∈ V) (le : SetAtMost V a U) (le' : SetAtMost V b U)
    (hs : S ∈ V) (s : Cartesian a b S) : SetAtMost V S U := by
  obtain ⟨_,ht,t,m⟩ := h
  exact d.compose hs ht hu (d.cart_le ha hb hu hu hs ht s t le le') m

theorem Ground.plus_one (d : Ground V) (hx : x ∈ V) (h : Squared V x)
    (ha : a ∈ x) (hb : b ∈ x) (ne : ¬a.Equiv b) :
    ∃ y ∈ V, (∀ z, z ∈ y ↔ z ∈ x ∨ z.Equiv x) ∧ SetAtMost V y x := by
  obtain ⟨y,hy,w⟩ := d.adjoin hx hx
  obtain ⟨_,ht,t,m⟩ := h
  refine ⟨_,hy,w,d.compose hy ht hx ?_ m⟩
  have av := d.trans hx ha
  have bv := d.trans hx hb
  let f (p z : Obj.{u}) := (z ∈ x ∧ p.Equiv (pairSet z a)) ∨
    (z.Equiv x ∧ p.Equiv (pairSet a b))
  apply d.map_bound ht hy f
  · unfold Binary f; ground_formula
  · rintro p z q w ep ez (⟨h,e'⟩|⟨h,e'⟩)
    · exact .inl ⟨(PSet.Mem.congr_left ez).mp h,ep.symm.trans
        (e'.trans (pairSet_congr ez (.refl _)))⟩
    exact .inr ⟨ez.symm.trans h,ep.symm.trans e'⟩
  · rintro p _ z _ v _ (h|h) (j|j)
    · exact (groundPair_inj (h.2.symm.trans j.2)).1
    · exact (ne (groundPair_inj (h.2.symm.trans j.2)).2).elim
    · exact (ne (groundPair_inj (j.2.symm.trans h.2)).2).elim
    · exact h.1.trans j.1.symm
  · intro z hz
    rcases (w _).mp hz with h'|h'
    · exact ⟨_,(t _).mpr ⟨_,h',_,ha,.refl _⟩,.inl ⟨h',.refl _⟩⟩
    exact ⟨_,(t _).mpr ⟨_,ha,_,hb,.refl _⟩,.inr ⟨h',.refl _⟩⟩

end IU1794.Extension.Internal.Ordinary.Total
end
