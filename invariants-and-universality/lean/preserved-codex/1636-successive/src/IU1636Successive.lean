import IU1636LiftPower
import IU1636LiftGuess
import IU1636Relabel

/-! §16.3.6. The actual shared two-step forcing and its W-name
consequences. Ordinary host application is stated separately because
the forcing algebra of the two stages is not the truth algebra Prop. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 IU1633.Names EastonBV
open IU.Root.Ch17.JointGroups

/-- Data in one universe. No external ccc or external size bound
on all names is imposed on the combined forcing. -/
structure ModelData (A : Type) [CompleteBooleanAlgebra A]
    (L : IntervalLadderSystem lam nu) (W : Name A) : Prop where
  continuum : NamedContinuum A lam
  powerNu : FinalPower A nu theta
  powerLam : FinalPower A lam theta
  streams : Streams A
  decoder : NamedOne A lam
  ladders : GuessTruth A L
  test : NamedDecoder W
  reals : RealHost W
  roster : RealList A
  lower : Lower A lam
  square : LabeledSquare W

/-- This specialization has no ground GCH hypothesis. -/
theorem ordinary_hosts {L : IntervalLadderSystem lam nu} {W : Name Prop}
    (h : ModelData Prop L W) : Coexistence :=
  coexistence_of_named_test (prop_continuum h.continuum) (prop_power h.powerNu)
    (prop_power h.powerLam) L W h.test.2.1 h.test.2.2.1

variable {g : IU1635.Gates theta nu} {L : IntervalLadderSystem lam nu}

theorem base_protection (gch : GroundGCH) (hc : g.Closed) (hcc : g.CC) :
    IU1635.RegularProtection g.Full := by
  have h : IU1635.Hyp (Order.succ nu) theta nu := by rw [succ_nu]; exact locked_hyp gch
  have hd : SparseSpectrum.ClosedBelow nu {p : g.Full // True} := by
    intro o ho a ha
    obtain ⟨p,hp⟩ := full_closed isRegular_aleph_one hc o ho (fun i => (a i).val)
      (fun _ _ hi => ha hi)
    exact ⟨⟨p,trivial⟩,hp⟩
  exact fun {_ _} hr hs => lockedBlock_protects_of_middle (fun _ : g.Full => True)
    (fun p => ⟨⟨p,trivial⟩,le_rfl⟩) hd (IU1635.Gates.combined_cc h hcc)
    (full_protects_gch isRegular_aleph_one gch hcc) hr hs

/-- Any specified positive iteration at the printed parameters is
continued. The gate, its host and the ladder system are parameters,
so clients can use this with the same witness in other branches. -/
theorem continue_graph (gch : GroundGCH) [Nonempty g.Full] (hc : g.Closed) (hcc : g.CC)
    (hu : IU1635.Universal g.Full (Order.succ nu) g.host)
    (hi : Intermediate (PosetRO g.Full) L) :
    ∃ (F : Table g.Full) (e : Roster), Wins F ∧ Function.Surjective e ∧
      Nontrivial (PosetRO (Pair F e)) ∧ IU1635.Preserves (Pair F e) ∧
      IU1635.CC (Pair F e) lam ∧ #(Pair F e) ≤ theta ∧
      ∃ W : Name (PosetRO (Pair F e)), ModelData (PosetRO (Pair F e)) L W := by
  have hh : IU1635.Hyp (Order.succ nu) theta nu := by rw [succ_nu]; exact locked_hyp gch
  have hp := countable_power_of_ch (ground_continuum gch)
  have hcl := full_closed isRegular_aleph_one hc
  obtain ⟨F,hw⟩ := table gch hc hcc hu
  obtain ⟨e,he⟩ := Record.roster (I := Fin 2) uncountable_lam.le hp
  let Q := Pair F e
  have nt : Nontrivial (PosetRO Q) :=
    let p := Classical.arbitrary Q
    ⟨⟨condition p,⊥,positive p⟩⟩
  have hpr : IU1635.Preserves Q := preserve hcl (base_protection gch hc hcc)
  have hcc' : IU1635.CC g.Full lam :=
    Eq.mp (congrArg (IU1635.CC g.Full) succ_nu) (IU1635.Gates.combined_cc hh hcc)
  have hchain : IU1635.CC Q lam := iteration_cc hp hcc'
  have hsize : #Q ≤ theta := iteration_size hp (IU1635.Gates.full_bound g hh)
  have hlist : RealList (PosetRO Q) := real_list hcl hp he
  have hlo := Pair.lower F e
  obtain ⟨W,hW⟩ := realization hw hcl he
  have hsq := relabel hlist hlo hW
  refine ⟨F,e,hw,he,nt,hpr,hchain,hsize,W,?_⟩
  exact ⟨named_continuum hlist hlo (hpr.1 _ uncountable_lam.le),
    lift_power (locked_hyp gch) hsize hchain nu_lt_lam.le hi.2.1,
    lift_power (locked_hyp gch) hsize hchain le_rfl hi.2.2.1,
    streams hlist hlo, square_to_name uncountable_lam.le (square_from_relabel hsq),
    same_ladders hcl hi.2.2.2.2.1,hW,all_reals hlist hW,hlist,hlo,hsq⟩

/-- Unconditional on any separate producer, uniform under ground GCH. -/
theorem successive (gch : GroundGCH) :
    ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧ Intermediate (PosetRO g.Full) L ∧
      ∃ (F : Table g.Full) (e : Roster), Wins F ∧ Function.Surjective e ∧
        Nontrivial (PosetRO (Pair F e)) ∧ IU1635.Preserves (Pair F e) ∧
        IU1635.CC (Pair F e) lam ∧ #(Pair F e) ≤ theta ∧
        ∃ W : Name (PosetRO (Pair F e)), ModelData (PosetRO (Pair F e)) L W := by
  obtain ⟨g,L,hn,hs,hz,hc,hcc,hu,hi⟩ := locked gch
  exact ⟨g,L,hn,hs,hz,hc,hcc,hu,hi,continue_graph gch hc hcc hu hi⟩
end IU.Model1636.Steps
