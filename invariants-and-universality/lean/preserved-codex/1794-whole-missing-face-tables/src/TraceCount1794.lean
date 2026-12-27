import DecisionTrace1794

/-! A single coded family inside the ground covers all ground partitions of the Cohen completion. -/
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

set_option maxHeartbeats 1600000 in
theorem CohenBits.count_le (c : CohenBits V K omegaCode H k v w)
    (d : Ground V) (s : SingularData V K M) (q : GroundPower V K Q)
    (ho : omegaCode ∈ K) (co : ¬Cofinal V omegaCode K)
    (o : OrderCode C R k) (hc : C ∈ V) (hr : R ∈ V)
    (hd : D ∈ V) (part : Partitions V C R K D) : SetAtMost V D K := by
  have hk := s.ground
  have le := c.condition_size d s q ho hc o
  obtain ⟨U,hu,pr⟩ := d.product hc hk
  have kk := d.inclusion hk hk (PSet.subset_iff.mpr fun _ h => h)
  obtain ⟨E,he,one,onto⟩ := d.square_le hk (s.square d) hc hk le kk hu pr
  have cover : ∀ p ∈ C, ∀ y ∈ K, ∃ j ∈ K, pairSet j (pairSet p y) ∈ E :=
    fun _ hp _ hy => onto _ ((pr _).mpr ⟨_,hp,_,hy,.refl _⟩)
  obtain ⟨b,hb,m⟩ := s.up s.short
  obtain ⟨T,ht,prod⟩ := d.product (d.trans hk hb) hk
  obtain ⟨A,ha,u⟩ := d.power ht
  obtain ⟨_,hl,l⟩ := d.graph_order s q hb ht prod ha u
  obtain ⟨Z,hz,r,le'⟩ := d.bounded_graphs s hb ha hl l
  have mv := d.trans hk s.short
  refine d.compose hd hz hk ?_ le'
  apply d.map_bound hz hd (Traces C R K E M)
  · unfold Binary Traces; ground_formula
  · intro x y z t ex ey h
    simpa only [Traces,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using h
  · intro _ _ F hf G hg t t'
    have f := (part F (d.trans hd hf)).mp hf
    have g := (part G (d.trans hd hg)).mp hg
    exact PSet.Mem.ext fun _ => ⟨fun h => PSet.subset_iff.mp (trace_sub f g t t') h,
      fun h => PSet.subset_iff.mp (trace_sub g f t' t) h⟩
  · intro F hf
    have fv := d.trans hd hf
    obtain ⟨_,hi,cut⟩ := c.uniform_cut d s ho co o hc hr he cover fv
    obtain ⟨_,hy,sub,bx,tr⟩ := d.decision_trace hc hk s.ordinal hi m hb ht prod he
      (fun _ hj _ hp _ hx _ hq _ hy => one _ hj
        _ ((pr _).mpr ⟨_,hp,_,hx,.refl _⟩) _ ((pr _).mpr ⟨_,hq,_,hy,.refl _⟩)) fv cut
    exact ⟨_,(r _).mpr ⟨(u _ hy).mpr sub,_,hi,bx⟩,tr⟩

end IU1794.Extension.Internal.Ordinary.Total
end
