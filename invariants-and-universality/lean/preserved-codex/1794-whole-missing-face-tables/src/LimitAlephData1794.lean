import GroundAlephs1794

/-! Use the given ground GCH law only at successor pairs. The old strong limit and power witnesses follow from the ground order of initials. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem LimitAleph.data (a : LimitAleph V M K) (d : Ground V) (h : GroundGCH V) :
    SingularData V K M := by
  obtain ⟨F,hf,u,r,_,t⟩ := a.path
  refine ⟨a.ground,a.ordinal,a.initial,?_,a.index,_,hf,u,t⟩
  intro x hx
  obtain ⟨_,hi,y,hy,e,l⟩ := t _ hx
  obtain ⟨_,hj,z,hz,e',m⟩ := t _ hy
  obtain ⟨w,⟨hw,yw,iw⟩,least⟩ := PSet.mem_wf.has_min
    {w : Obj.{u} | w ∈ K ∧ y ∈ w ∧ SetInitial V w}
    ⟨z,hz,m,((r _ hz).mp ⟨_,hj,e'⟩).2⟩
  have next : NextInitial V y w :=
    ⟨yw,iw,fun j hj h' i => least j ⟨a.ordinal.trans hw hj,h',i⟩ hj⟩
  have v := d.trans a.ground hy
  have xv := d.trans a.ground hx
  obtain ⟨o,init⟩ := (r _ hy).mp ⟨_,hi,e⟩
  obtain ⟨_,_,hp,p,_,hb,b,sur,_⟩ := h _ v _ (d.trans a.ground hw)
    (a.ordinal.element hy) (a.ordinal.element hw) o init next
  obtain ⟨_,hs,s⟩ := d.power xv
  have sub : x ⊆ y := PSet.subset_iff.mpr fun _ h => (a.ordinal.element hy).trans l h
  exact ⟨_,hs,s,_,hw,d.compose hs hp (d.trans a.ground hw)
    (d.power_le v xv hp hs p s (d.inclusion xv v sub)) ⟨_,hb,fun _ h => (b.2 _ h).2,sur⟩⟩

theorem LimitAleph.power (a : LimitAleph V M K) (h : GroundGCH V)
    (m : NextInitial V omegaCode M) (hq : Q ∈ V) (o : OrdinalDomain Q)
    (next : NextInitial V K Q) : GroundPower V K Q :=
  ⟨hq,o,next.1,next.2.1,(h _ a.ground _ hq a.ordinal o (PSet.subset_iff.mpr fun _ t =>
    a.ordinal.trans (a.ordinal.trans a.index m.1) t) a.initial next).2⟩

end IU1794.Extension.Internal.Ordinary.Total
end
