import IU11122OpenCoverLower

set_option maxHeartbeats 9000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν p q r s t i e : V.obj}
variable {A B U K H E G T : V.obj} {a h D : N V}

/-- For a given catalog entry, use that entry once, then the empty code
at every positive internal index. The total is constant after index zero. -/
theorem single_open_cover (pr : Probability V.toSets S c ν)
    (book : OpenBook V S c K H) (mi : V.mem i K) (sub : V.sub A (V.app H i)) :
    ∃ p E s, OpenCover V K H c A p E ∧ Totals V ν E s ∧
      V.app p V.empty = i ∧ V.app E V.empty = V.app H i ∧ V.app s V.empty = V.empty ∧
      ∀ n, V.mem n V.omega → n ≠ V.empty →
        V.app p n = openPad V ∧ V.app E n = V.empty ∧ V.app s n = V.app ν (V.app H i) := by
  obtain ⟨p,mp,p0,ps⟩ := first_then_constant mi (pad_mem book.1)
  obtain ⟨E,ls,dec⟩ := make_event_list book mp
  have e0 := ls.2.2 _ V.laws.infinity.1.1
  rw [p0] at e0
  have es (n) (mn : V.mem n V.omega) (ne : n ≠ V.empty) : V.app E n = V.empty := by
    have hdec := dec n mn
    rw [ps n mn ne] at hdec
    exact decode_pad_iff.mp hdec
  have cov : OpenCover V K H c A p E := by
    refine ⟨ls,fun y m => ⟨_,V.laws.infinity.1.1,?_⟩⟩
    rw [e0]
    exact sub y m
  obtain ⟨T,cuts⟩ := all_cuts V
  have charge := pr.2.2.1 _ (book.2.1.2 _ mi).1
  obtain ⟨s,ms,s0,ss⟩ := first_then_constant ((cuts _).mpr (zero_cut V)) ((cuts _).mpr charge)
  have tot : Totals V ν E s := by
    refine ⟨⟨T,ms⟩,s0,?_⟩
    intro n mn
    refine ⟨(cuts _).mp (ms.2 n mn).1,?_⟩
    rw [ss _ (V.laws.infinity.1.2 _ mn) (V.succ_ne n)]
    by_cases eq : n = V.empty
    · subst n
      exact .inl ⟨s0,by rw [e0]⟩
    exact .inr (.inl ⟨by rw [es n mn eq]; exact pr.2.2.2.1,ss n mn eq⟩)
  exact ⟨p,E,s,cov,tot,p0,e0,s0,fun n mn ne => ⟨ps n mn ne,es n mn ne,ss n mn ne⟩⟩

/-- A witness shared by all covers must lie in the charge of every
single covering entry, including entries whose charge is zero. -/
theorem single_open_test (pr : Probability V.toSets S c ν)
    (book : OpenBook V S c K H) (mi : V.mem i K) (sub : V.sub A (V.app H i))
    (all : ∀ p E s, OpenCover V K H c A p E → Totals V ν E s →
      ∃ n, V.mem n V.omega ∧ V.mem r (V.app s n)) : V.mem r (V.app ν (V.app H i)) := by
  obtain ⟨p,E,s,cov,tot,_,_,s0,ss⟩ := single_open_cover pr book mi sub
  obtain ⟨n,mn,mr⟩ := all p E s cov tot
  by_cases eq : n = V.empty
  · rw [eq,s0] at mr
    exact (V.laws.empty_spec _ mr).elim
  rw [(ss n mn eq).2.2] at mr
  exact mr

end
end IU11122
