import DiagramPower1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

theorem metric_roster {Q : M.obj} (q : Fractions M Q) (count : M.AtMost Q M.omega) :
    ∃ Z T, M.AtMost Z (M.power M.K) ∧ Roster M M.K Q Z T := by
  let k := M.K
  obtain ⟨B,size,box⟩ := diagram_power count
  let env := push M.empty (push M.one (push (frac (twoRadius M)) (push M.omega (push k (M.env Q)))))
  obtain ⟨Z,c⟩ := M.cut B env
    (fun s => ∃ t, Entry M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) t)
    (by apply D.some; apply dEntry)
  have read (z) : M.mem z Z ↔ ∃ t, Member M k Q z t := by
    constructor
    · intro hz
      obtain ⟨_,t,e⟩ := (c _).mp hz
      exact ⟨t,(entry_iff q).mp e⟩
    · rintro ⟨t,h⟩
      have a := (entry_iff q).mpr h
      obtain ⟨H,d,rfl,g⟩ := h
      exact (c _).mpr ⟨box H d t g,t,a⟩
  obtain ⟨L,l⟩ := M.relate Z (M.power (M.power k)) env
    (fun s => Entry M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1)) (by apply dEntry)
  change M.Rel Z (M.power (M.power k)) L
    (Entry M M.empty M.one (frac (twoRadius M)) M.omega k Q) at l
  obtain ⟨T,m,e⟩ := ZFCModel.select l (fun z hz => by
    obtain ⟨t,h⟩ := (read _).mp hz
    refine ⟨t,(M.laws.power_spec _ _).mpr ?_,(entry_iff q).mpr h⟩
    obtain ⟨H,d,_,g⟩ := h
    exact fun V hv => (M.laws.power_spec _ _).mpr
      (fun y hy => g.subset _ (g.metric.subsets _ hv _ hy)))
  refine ⟨Z,T,ZFCModel.trans (sub_bound (b := B) (fun _ h => ((c _).mp h).1)) size,
    m,fun z t => ⟨?_,?_⟩⟩
  · intro h
    have hz := (read _).mpr ⟨t,h⟩
    exact ⟨hz,member_unique ((entry_iff q).mp (e _ hz)) h⟩
  · rintro ⟨hz,rfl⟩
    exact (entry_iff q).mp (e _ hz)


end IU1796.History
