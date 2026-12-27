import NaturalBound1794

/-! An internal square of omega and a uniform bound on two countable factors below any uncountable ordinal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem Ground.natural_square (d : Ground V) (ho : omegaCode ∈ V) : Squared V omegaCode := by
  apply (d.grid_compare ho omega_ord _).resolve_right (not_not.mpr (omega_initial V))
  intro m hm
  obtain ⟨n,e⟩ := (ticks m).mp hm
  have hb : tick (n+1) ∈ (omegaCode : Obj.{u}) := tick_in _
  have low (x) (h : Weak x m) : x ∈ tick (n+1) := by
    have mb := (PSet.Mem.congr_left e).mpr (tick_lt n (n+1) (by omega))
    exact h.elim (fun t => (omega_ord.element hb).trans mb t)
      (fun t => (PSet.Mem.congr_left t).mpr mb)
  have hv := d.trans ho hb
  obtain ⟨Z,hz,pr⟩ := d.product hv hv
  obtain ⟨I,_,v,r⟩ := finite_level hb
  obtain ⟨_,hi,w,t⟩ := level_of_finite (I × I)
  have mem (p : I × I) := (pr _).mpr ⟨_,r.inside p.1,_,r.inside p.2,.refl _⟩
  obtain ⟨_,hf,u,a⟩ := d.graph_of_values (d.trans ho hi) hz t _ mem
  refine ⟨_,hz,fun _ _ _ _ m n => (pr _).mpr ⟨_,low _ m,_,low _ n,.refl _⟩,
    _,hi,_,hf,fun _ h => (u.2 _ h).2,fun z h => ?_⟩
  obtain ⟨_,hx,_,hy,eq⟩ := (pr _).mp h
  obtain ⟨i,ex⟩ := (r.all _).mp hx
  obtain ⟨j,ey⟩ := (r.all _).mp hy
  exact ⟨_,t.inside (i,j),(PSet.Mem.congr_left (pairSet_congr (.refl _)
    (eq.trans (pairSet_congr ex ey)))).mpr (a (i,j))⟩

theorem Ground.natural_factors (d : Ground V) (hk : K ∈ V) (ord : OrdinalDomain K)
    (ho : omegaCode ∈ K) (hj : J ∈ K) (ha : a ∈ V) (pa : Cartesian J omegaCode a)
    (hb : b ∈ V) (pb : Cartesian a omegaCode b) : Short V K b := by
  have hv := d.trans hk ho
  have one (x) (hx : x ∈ K) (y) (hy : y ∈ V) (r : Cartesian x omegaCode y) : Short V K y :=
    d.short_times hv (omega_initial V) (d.natural_square hv) (tick_in 0) (tick_in 1)
      (tick_ne _ _ (by omega)) hk ord ho hx hv (d.self_le hv) hy r
  obtain ⟨_,hi,m⟩ := one J hj a ha pa
  have iv := d.trans hk hi
  obtain ⟨_,ht,pr⟩ := d.product iv hv
  exact (one _ hi _ ht pr).down d hk hb ht (d.cart_le ha hv iv hv hb ht pb pr m (d.self_le hv))

end IU1794.Extension.Internal.Ordinary.Total
end
