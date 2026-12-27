import LevelCut1794

/-! Uniformize the finite cutoffs in V. The uncountable-cofinality hypothesis is applied to this internal sequence. -/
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

def FirstOutput (F x y : Obj.{u}) := pairSet x y ∈ F ∧ ∀ z ∈ y, ¬pairSet x z ∈ F

theorem Ground.first_values (d : Ground V) (ho : O ∈ V) (hk : K ∈ V)
    (ord : OrdinalDomain K) (hf : F ∈ V) (h : ∀ x ∈ O, ∃ y ∈ K, pairSet x y ∈ F) :
    ∃ t ∈ V, SetFunction O K t ∧ ∀ z ∈ t, z ∈ F := by
  have fm : Binary V (FirstOutput F) := by unfold Binary FirstOutput; ground_formula
  have ext : Compatible (FirstOutput F) := by
    intro x y z w ex ey a
    simpa only [FirstOutput,PSet.Mem.congr_right ey,PSet.Mem.congr_left (pairSet_congr ex ey),
      PSet.Mem.congr_left (pairSet_congr ex (.refl _))] using a
  obtain ⟨t,ht,p,m⟩ := d.relation ho hk _ fm ext
  refine ⟨_,ht,⟨p,fun x hx => ⟨?_,?_⟩⟩,?_⟩
  · obtain ⟨y,⟨hy,e⟩,u⟩ := PSet.mem_wf.has_min {y : Obj.{u} | y ∈ K ∧ pairSet x y ∈ F} (h _ hx)
    exact ⟨_,hy,(m _ hx _ hy).mpr ⟨e,fun _ hz v => u _ ⟨ord.trans hy hz,v⟩ hz⟩⟩
  · intro y hy z hz a b
    have ca := (m _ hx _ hy).mp a
    have cb := (m _ hx _ hz).mp b
    rcases ord.linear _ hy _ hz with t|t|t
    · exact (cb.2 _ t ca.1).elim
    · exact t
    · exact (ca.2 _ t cb.1).elim
  · intro z h
    obtain ⟨_,hx,_,hy,e⟩ := p _ h
    exact (PSet.Mem.congr_left e).mpr ((m _ hx _ hy).mp ((PSet.Mem.congr_left e).mp h)).1

set_option maxHeartbeats 1800000 in
theorem CohenBits.uniform_cut (c : CohenBits V K omegaCode H k v w)
    (d : Ground V) (s : SingularData V K M) (ho : omegaCode ∈ K) (co : ¬Cofinal V omegaCode K)
    (o : OrderCode C R k) (hc : C ∈ V) (hr : R ∈ V)
    (he : E ∈ V) (cover : ∀ q ∈ C, ∀ y ∈ K, ∃ j ∈ K, pairSet j (pairSet q y) ∈ E)
    (hf : F ∈ V) :
    ∃ i ∈ K, ∀ p ∈ C, (∃ y ∈ K, pairSet p y ∈ F) → MeetsDecision C R K E F i p := by
  have hk := s.ground
  have ov := d.trans hk ho
  obtain ⟨T,_,N,u⟩ := d.level_pool ov hk
  have ht := u.entries
  have hn := u.inside
  have hh := c.data
  have fm : Binary V (LevelCut C R K omegaCode H T N E F) := by
    unfold Binary LevelCut Level SingleOn Cell tag3 MeetsDecision
    ground_formula
  have ext : Compatible (LevelCut C R K omegaCode H T N E F) := by
    intro x y z a ex ey t
    simpa only [LevelCut,Level,SingleOn,MeetsDecision,
      PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using t
  obtain ⟨G,hg,_,m⟩ := d.relation ov hk _ fm ext
  have hits (n) (h : n ∈ omegaCode) : ∃ i ∈ K, pairSet n i ∈ G := by
    obtain ⟨_,hi,t⟩ := c.level_cut s u o cover F h
    exact ⟨_,hi,(m _ h _ hi).mpr t⟩
  obtain ⟨_,ht',fn,sub⟩ := d.first_values ov hk s.ordinal hg hits
  obtain ⟨i,hi,b⟩ := s.bounded co ht' fn
  refine ⟨_,hi,fun p hp a => ?_⟩
  obtain ⟨q,eq⟩ := (o.carrier _).mp hp
  obtain ⟨n,hn,lv⟩ := c.on_level d hk ov u q
  obtain ⟨j,hj,e⟩ := (fn.2 _ hn).1
  obtain ⟨_,_,_,hj',e'⟩ := b _ e
  have ji := (PSet.Mem.congr_left (groundPair_inj e').2).mpr hj'
  have lv' : Level K omegaCode H T N n p := by
    simpa only [Level,Cell,tag3,PSet.Mem.congr_left (pairSet_congr (.refl _) eq)] using lv
  obtain ⟨_,hu,t⟩ := (m _ hn _ hj).mp (sub _ e) _ hp lv' a
  exact ⟨_,(s.ordinal.element hi).trans ji hu,t⟩

end IU1794.Extension.Internal.Ordinary.Total
end
