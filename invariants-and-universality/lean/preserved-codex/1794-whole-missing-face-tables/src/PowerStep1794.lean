import PowerTest1794

/-! Separate and select the least power cardinal below K for every smaller ordinal at once. This constructs an actual ground graph. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def FirstPower (S N x y : Obj.{u}) :=
  PowerTest S N x y ∧ ∀ z ∈ y, ¬PowerTest S N x z

set_option maxHeartbeats 800000 in
theorem Ground.power_step (d : Ground V) (w : WellOrderable V) (s : SingularData V K M) :
    ∃ G ∈ V, SetFunction K K G ∧ ∀ x ∈ K, ∀ y ∈ K, pairSet x y ∈ G → IsPowerOrdinal V x y := by
  have hk := s.ground
  obtain ⟨S,hs,p⟩ := d.power hk
  obtain ⟨_,ht,pr⟩ := d.product hk hs
  obtain ⟨N,hn,u⟩ := d.power ht
  have fm : Binary V (FirstPower S N) := by unfold Binary FirstPower PowerTest SingleOn;ground_formula
  have ex : Compatible (FirstPower S N) := by
    intro x y z a e t m
    simpa only [FirstPower,PowerTest,SingleOn,PSet.Mem.congr_right e,PSet.Mem.congr_right t] using m
  obtain ⟨F,hf,_,r⟩ := d.relation hk hk _ fm ex
  have find (x) (hx : x ∈ K) : ∃ y ∈ K, pairSet x y ∈ F ∧ IsPowerOrdinal V x y := by
    obtain ⟨Q,h⟩ := d.power_code w (d.trans hk hx) (s.ordinal.element hx)
    have t : IsPowerOrdinal V x Q := ⟨h.initial,h.subsets⟩
    have q := d.below_limit s hx h.ground h.ordinal t
    obtain ⟨_,ha,v,b⟩ := h.subsets
    have test := fun y hy => d.power_test hk s.ordinal hs p pr hn u hx (y := y) hy ha v
    have rev := d.bij_reverse h.ground ha b
    obtain ⟨_,hg,fn,sur,_⟩ := b
    refine ⟨_,q,(r _ hx _ q).mpr ⟨(test _ q).mpr ⟨_,hg,fun _ a => (fn.2 _ a).2,sur⟩,
      fun i hi m => ?_⟩,t⟩
    exact h.initial i hi (d.compose h.ground ha (d.trans h.ground hi)
      rev ((test _ (s.ordinal.trans q hi)).mp m))
  obtain ⟨_,hg,fn,sub⟩ := d.first_values hk hk s.ordinal hf (fun x hx => by
    obtain ⟨_,hy,h,_⟩ := find x hx
    exact ⟨_,hy,h⟩)
  refine ⟨_,hg,fn,fun x hx y hy h => ?_⟩
  obtain ⟨_,hz,t,l⟩ := find x hx
  have a := (r _ hx _ hy).mp (sub _ h)
  have b := (r _ hx _ hz).mp t
  rcases s.ordinal.linear _ hz _ hy with m|m|m
  · exact (a.2 _ m b.1).elim
  · simpa only [IsPowerOrdinal,SetInitial,SetAtMost,SetBijection,SetFunction,
      PSet.Mem.congr_right m] using l
  · exact (b.2 _ m a.1).elim

end IU1794.Extension.Internal.Ordinary.Total
end
