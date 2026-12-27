import FirstUncountable1794

/-! Pull a hypothetical short cofinal map back to the ground aleph index, using least upper stages of the actual ordinal enumeration. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem LimitAleph.cofinality (a : LimitAleph V M K) (d : Ground V) (h : GroundGCH V)
    (m : NextInitial V omegaCode M) (q : GroundPower V K Q) :
    ∀ J ∈ M, ¬Cofinal V J K := by
  rintro J hj ⟨f,hf,fn,sur⟩
  have mv := d.trans a.ground a.index
  have jv := d.trans mv hj
  have hk := a.ground
  obtain ⟨F,hF,u,_,ord,co⟩ := a.path
  let r (x y : Obj.{u}) := ∃ b ∈ K, ∃ z ∈ K, pairSet x b ∈ f ∧ pairSet y z ∈ F ∧ b ∈ z
  have fm : Binary V r := by unfold Binary r;ground_formula
  have ex : Compatible r := by
    intro x y z w ex ey t
    simpa only [r,PSet.Mem.congr_left (pairSet_congr ex (.refl _)),
      PSet.Mem.congr_left (pairSet_congr ey (.refl _))] using t
  obtain ⟨G,hg,_,l⟩ := d.relation jv mv r fm ex
  have all (x) (hx : x ∈ J) : ∃ y ∈ M, pairSet x y ∈ G := by
    obtain ⟨_,hb,e⟩ := (fn.2 x hx).1
    obtain ⟨_,hy,_,hz,t,v⟩ := co _ hb
    exact ⟨_,hy,(l x hx _ hy).mpr ⟨_,hb,_,hz,e,t,v⟩⟩
  obtain ⟨_,ht,t,sub⟩ := d.first_values jv mv (a.ordinal.element a.index) hg all
  apply d.first_uncountable (a.data d h) q m hj
  refine ⟨_,ht,t,fun i hi => ?_⟩
  obtain ⟨_,hx,e⟩ := (u.2 i hi).1
  obtain ⟨_,hj',_,hb,ef,m'⟩ := sur _ hx
  obtain ⟨_,hy,w⟩ := (t.2 _ hj').1
  obtain ⟨_,hb',_,hz,ef',g',v⟩ := (l _ hj' _ hy).mp (sub _ w)
  have eq := (fn.2 _ hj').2 _ hb _ hb' ef ef'
  exact ⟨_,hj',_,hy,w,(ord _ hi _ hy _ hx _ hz e g').mpr ((a.ordinal.element hz).trans v
    ((PSet.Mem.congr_right eq).mp m'))⟩

end IU1794.Extension.Internal.Ordinary.Total
end
