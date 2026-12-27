import IU846Capital

/-! A ticket has fair weight exactly 2^(-i-1). An internally finite
collection with no ticket before q has weight strictly below 2^(-q),
since it omits a further positive all-zero cylinder. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (NN Mass mass allY)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L m t s A : M}
variable (h : d.Inputs K) (hl : d.fair L)
  (c : Coupled d (allY d.C) L m) (lm : IU842.law d.z d.w (allY d.C) m)
include hl c lm

theorem cell (Q : NatI h.zf) (P : M → Prop) (dp : IU842.D₁ P) :
    ∃ B, spec B (fun y => E y d.C ∧ ∀ j, E j Q.val → (ap y j d.o ↔ P j)) ∧
      mass (zf842 h.zf) m B = grid h Q 1 := by
  obtain ⟨z,zc,ez⟩ := Dense.bitTape h P dp
  obtain ⟨s,fs,sz⟩ := wordPrefix h zc Q.nat
  obtain ⟨B,v,bs,lv,ep⟩ := hl.2 _ s Q.nat fs
  have eq := (matchExists h ep.1).unique (cutMassAt h c lm lv) (epsMatch h Q ep)
  refine ⟨B,fun y => (bs y).trans (and_congr_right fun yc => ?_),Mass.ext eq⟩
  rw [prefixAgrees h zc fs sz yc]
  unfold IU822Internal.DiagProb.agrees
  simp only [memDef,app822]
  constructor
  · exact fun a j jq => (a j jq d.o).trans (ez _ (natSub h.zf Q.nat _ jq))
  · intro e j jq
    have nj := natSub h.zf Q.nat _ jq
    exact sameBit h yc zc nj ((e _ jq).trans (ez j nj).symm)

theorem ticketMeasure (I : NatI h.zf) :
    ∃ B, spec B (fun y => E y d.C ∧ ticket d y I.val) ∧
      mass (zf842 h.zf) m B = grid h I.next 1 := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨B,b,massB⟩ := cell h hl c lm I.next (fun j => j = I.val) (by fm)
  refine ⟨B,fun y => (b y).trans (and_congr_right fun _ => ?_),massB⟩
  constructor
  · intro e
    refine ⟨(e _ (NN.nextGt I)).mpr rfl,fun j ji p => ?_⟩
    obtain rfl := (e j ((I.step _).mpr (.inl ji))).mp p
    exact lt_irrefl I ji
  · intro a j jn
    rcases (I.step _).mp jn with ji|rfl
    · exact iff_of_false (a.2 j ji) (by rintro rfl;exact lt_irrefl I ji)
    · exact iff_of_true a.1 rfl

theorem zeroCell (Q : NatI h.zf) :
    ∃ B, spec B (fun y => E y d.C ∧ ∀ j, E j Q.val → ¬ ap y j d.o) ∧
      mass (zf842 h.zf) m B = grid h Q 1 := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨B,b,massB⟩ := cell h hl c lm Q (fun j => ¬ j = j) (by fm)
  simp only [not_true_eq_false,iff_false] at b
  exact ⟨B,b,massB⟩

theorem early (Q R : NatI h.zf) (a : reserve h.zf t s R.val A)
    (rich : grid h Q 1 ≤ mass (zf842 h.zf) m A) :
    ∃ i, E i Q.val ∧ paid h.zf t i s := by
  by_contra fail
  have z := zf842 h.zf
  obtain ⟨B,b,mb⟩ := zeroCell h hl c lm Q
  obtain ⟨C,g,mg⟩ := zeroCell h hl c lm (Q+R)
  have qr : Q ≤ Q+R := le_add_of_nonneg_right (NN.nonneg _)
  have rq : R ≤ Q+R := le_add_of_nonneg_left (NN.nonneg _)
  have ab : sub A B := by
    intro y ya
    obtain ⟨yc,i,ir,it,p⟩ := (a _).mp ya
    let I : NatI h.zf := ⟨i,natSub h.zf R.nat _ ir⟩
    have le : Q ≤ I := le_of_not_gt (fun lt => fail ⟨i,lt,p⟩)
    exact (b _).mpr ⟨yc,fun j jq => it.2 j (le _ jq)⟩
  have cb : sub C B := by
    intro y yC
    obtain ⟨yc,none⟩ := (g _).mp yC
    exact (b _).mpr ⟨yc,fun j jq => none j (qr _ jq)⟩
  have dis (y : M) (ya : E y A) (yC : E y C) : False := by
    obtain ⟨_,i,ir,it,_⟩ := (a _).mp ya
    exact ((g _).mp yC).2 _ (rq i ir) it.1
  have cc : sub C d.C := fun _ e => ((g _).mp e).1
  obtain ⟨U,uc,eu⟩ := z.fieldUnion (z.fullField d.C) a.domain cc
  have ub : sub U B := fun _ e => ((eu _).mp e).elim (ab _) (cb _)
  have lt := z.massMono lm ub (show sub B d.C from fun _ e => ((b _).mp e).1)
  rw [mb,← z.massSplit lm a.domain cc uc dis eu,mg] at lt
  have pos : 0 < grid h (Q+R) 1 := by
    rw [← gridZero h (Q+R)]
    exact (gridLt h (Q+R) 0 1).mpr (NN.nextGt 0)
  exact (not_lt_of_ge (lt.trans rich)) (lt_add_of_pos_right _ pos)

end IU846.Machine
