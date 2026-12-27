import CollapseGraph1794

/-! A short product fits an ordinal below a strong limit. Both iterates of
power are taken inside the ground, with their actual comparison graphs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def StrongLimitCode (V K : Obj.{u}) :=
  ∀ x ∈ K, ∃ S ∈ V, FullSubsets V x S ∧ ∃ y ∈ K, SetAtMost V S y

theorem OrdinalDomain.element (o : OrdinalDomain K) (ha : a ∈ K) : OrdinalDomain a := by
  refine ⟨?_,fun _ h _ t => o.linear _ (o.trans ha h) _ (o.trans ha t)⟩
  intro y hy x hx
  rcases o.linear x (o.trans (o.trans ha hy) hx) a ha with l|l|l
  · exact l
  · have ay := (PSet.Mem.congr_left l).mp hx
    exact (PSet.mem_wf.transGen.irrefl.irrefl a (.tail (.single ay) hy)).elim
  exact (PSet.mem_wf.transGen.irrefl.irrefl a (.tail (.tail (.single l) hx) hy)).elim

theorem OrdinalDomain.max (o : OrdinalDomain K) (ha : a ∈ K) (hb : b ∈ K) :
    ∃ t ∈ K, a ⊆ t ∧ b ⊆ t := by
  rcases o.linear a ha b hb with e|e|e
  · exact ⟨_,hb,PSet.subset_iff.mpr fun _ h => (o.element hb).trans e h,
      PSet.subset_iff.mpr fun _ h => h⟩
  · exact ⟨_,hb,PSet.subset_iff.mpr fun _ h => (PSet.Mem.congr_right e).mp h,
      PSet.subset_iff.mpr fun _ h => h⟩
  · exact ⟨_,ha,PSet.subset_iff.mpr fun _ h => h,
      PSet.subset_iff.mpr fun _ h => (o.element ha).trans e h⟩

theorem Ground.pair_power (d : Ground V) (ht : t ∈ V) (p : FullSubsets V t S)
    (q : FullSubsets V S T) (hx : x ∈ t) (hy : y ∈ t) : pairSet x y ∈ T := by
  have xv := d.trans ht hx
  have yv := d.trans ht hy
  apply (q _ (d.ordered xv yv)).mpr
  apply PSet.subset_iff.mpr
  intro w hw
  rcases PSet.mem_pair.mp hw with e|e
  · apply (PSet.Mem.congr_left e).mpr
    exact (p _ (d.single xv)).mpr (PSet.subset_iff.mpr fun _ h =>
      (PSet.Mem.congr_left (PSet.mem_singleton.mp h)).mpr hx)
  · apply (PSet.Mem.congr_left e).mpr
    apply (p _ (d.pair xv yv)).mpr
    apply PSet.subset_iff.mpr
    intro z hz
    rcases PSet.mem_pair.mp hz with ez|ez
    · exact (PSet.Mem.congr_left ez).mpr hx
    · exact (PSet.Mem.congr_left ez).mpr hy

theorem Ground.short_product (d : Ground V) (ord : OrdinalDomain K)
    (hK : K ∈ V) (lim : StrongLimitCode V K) (hj : J ∈ K) (hm : M ∈ K)
    (ht : t ∈ V) (prod : Cartesian J M t) : ∃ i ∈ K, SetAtMost V t i := by
  obtain ⟨u,hu,s,r⟩ := ord.max hj hm
  obtain ⟨S,hs,p,y,hy,le⟩ := lim _ hu
  obtain ⟨T,hT,q⟩ := d.power hs
  obtain ⟨W,hw,w,i,hi,b⟩ := lim _ hy
  have m := d.power_le (d.trans hK hy) hs hw hT w q le
  have sub : t ⊆ T := by
    apply PSet.subset_iff.mpr
    intro z hz
    obtain ⟨_,hx,_,hy',e⟩ := (prod _).mp hz
    exact (PSet.Mem.congr_left e).mpr (d.pair_power (d.trans hK hu) p q
      (PSet.subset_iff.mp s hx) (PSet.subset_iff.mp r hy'))
  exact ⟨_,hi,d.compose ht hT (d.trans hK hi) (d.inclusion ht hT sub)
    (d.compose hT hw (d.trans hK hi) m b)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
