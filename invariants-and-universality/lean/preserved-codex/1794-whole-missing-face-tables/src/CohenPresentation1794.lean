import DecodeFinite1794

/-! An unconditional ground presentation of finite-condition Cohen forcing. Its elements are exactly all finite graphs coded at the old columns. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}

theorem Ground.conditions_in (d : Ground V) (hk : K ∈ V) (ho : omegaCode ∈ V)
    (a : Enumeration K v) (b : Enumeration omegaCode w) (hw : W ∈ V) (c : SamePlace W w) :
    finiteConditions v w ∈ V := by
  obtain ⟨T,ht,pr⟩ := d.product hk ho
  obtain ⟨A,ha,pa⟩ := d.product ho ht
  obtain ⟨N,hn,pn⟩ := d.power ha
  obtain ⟨S,hs,ps⟩ := d.power ht
  have fm : Formula V (fun x => FiniteList T N x ∧ ConsistentBits K W x) := by
    unfold FiniteList SingleOn ConsistentBits
    ground_formula
  obtain ⟨Y,hy,m⟩ := d.sep hs _ fm
  suffices (finiteConditions v w).Equiv Y from (PSet.Mem.congr_left this).mpr hy
  apply PSet.Mem.ext
  intro x
  constructor
  · intro hx
    obtain ⟨p,e⟩ := PSet.mem_def.mp hx
    obtain ⟨hp,sub,u⟩ := d.finite_code hk ho a b ht pr pa pn p
    exact (PSet.Mem.congr_left e).mpr ((m _).mpr ⟨(ps _ hp).mpr sub,u,consistent_key a b c p⟩)
  · intro hx
    obtain ⟨h,f,t⟩ := (m _).mp hx
    exact decode_finite a b c pr ((ps x (d.trans hs h)).mp h) f t

theorem Ground.cohen_presentation (d : Ground V) (hk : K ∈ V) (ho : omegaCode ∈ K) :
    ∃ (κ : Cardinal.{u+1}) (v : Carrier κ → Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u}),
      Enumeration K v ∧ Enumeration omegaCode w ∧ finiteConditions v w ∈ V ∧
      ∃ R ∈ V, OrderCode (finiteConditions v w) R (graphKey v w) ∧
        ∃ H, CohenBits V K omegaCode H (graphKey v w) v w := by
  obtain ⟨κ,v,a⟩ := column_enum K
  have ov := d.trans hk ho
  obtain ⟨w,b,_,hw,c⟩ := d.column_twins ov
  have hc := d.conditions_in hk ov a b hw c
  obtain ⟨_,hr,o⟩ := d.add_graph_order a b hc
  exact ⟨κ,v,w,a,b,hc,_,hr,o,d.add_graph_bits a b hk ov hc⟩

end IU1794.Extension.Internal.Ordinary.Total
end
