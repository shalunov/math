import PowerOrdinal1794

/-! Order an internal set using the first preimage of a ground ordinal cover. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def OrderedBy (Q h x y : Obj.{u}) :=
  ∃ i ∈ Q, ∃ j ∈ Q, First h i x ∧ First h j y ∧ i ∈ j

theorem Ground.arrange (d : Ground V) (ha : a ∈ V) (hq : Q ∈ V) (oq : OrdinalDomain Q)
    (le : SetAtMost V a Q) : ∃ L ∈ V, Arrangement a L := by
  obtain ⟨h,hh,u,v⟩ := le
  have fm : Binary V (OrderedBy Q h) := by unfold Binary OrderedBy First; ground_formula
  have ext : Compatible (OrderedBy Q h) := by
    intro x y z w ex ey hh
    simpa only [OrderedBy,First,PSet.Mem.congr_left (pairSet_congr (.refl _) ex),
      PSet.Mem.congr_left (pairSet_congr (.refl _) ey)] using hh
  obtain ⟨L,hl,_,m⟩ := d.relation ha ha _ fm ext
  refine ⟨_,hl,?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,t⟩ := oq.first (v _ hx)
    obtain ⟨j,hj,r⟩ := oq.first (v _ hy)
    rcases oq.linear _ hi _ hj with l|l|l
    · exact .inl ((m _ hx _ hy).mpr ⟨_,hi,_,hj,t,r,l⟩)
    · exact .inr (.inl (u _ hj _ hx _ hy
        ((PSet.Mem.congr_left (pairSet_congr l (.refl _))).mp t.1) r.1))
    · exact .inr (.inr ((m _ hy _ hx).mpr ⟨_,hj,_,hi,r,t,l⟩))
  · rintro f ⟨x,hx,fx⟩
    obtain ⟨_,hi,t⟩ := oq.first (v _ hx)
    obtain ⟨i,⟨hi',w,hw,fw,r⟩,mi⟩ := PSet.mem_wf.has_min
      {i : Obj.{u} | i ∈ Q ∧ ∃ w ∈ a, f w ∧ First h i w} ⟨_,hi,_,hx,fx,t⟩
    refine ⟨_,hw,fw,fun y hy e fy => ?_⟩
    obtain ⟨j,hj,_,hp,t',r',l⟩ := (m _ hy _ hw).mp e
    exact mi _ ⟨hj,_,hy,fy,t'⟩ ((PSet.Mem.congr_right (oq.unique hp hi' r' r)).mp l)

end IU1794.Extension.Internal.Ordinary.Total
end
