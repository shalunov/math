import IU8101Sections

/-! Holding a given representative fixed during saturation of the
remaining coordinates. The modified family is constructed in M. -/
open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2100000
set_option maxRecDepth 5100

def diagonal (M : Model.{u}) (Y : M.obj) := tab M Y id

theorem diagonalV {Y : Γ → M.obj} (v : V A Y) : V A (fun t => diagonal M (Y t)) := by
  unfold diagonal tab id
  apply V.pick (V.const _)
  fo

variable {Y d c R X Dm C E I K x y : M.obj}

theorem diagonal_iff (h : M.mem x Y) (y : M.obj) : M.atPair (diagonal M Y) x y ↔ x = y := by
  obtain ⟨a,b⟩ := tab_spec Y (V.root M)
  change M.mem (M.ordered x y) (tab M Y (fun i => i)) ↔ _
  rw [a]
  constructor
  · rintro ⟨j,u,l⟩
    obtain ⟨rfl,r⟩ := op_inj (M:=M) l
    exact ((b x h).symm.trans r.symm)
  · rintro rfl
    exact ⟨x,h,by rw [b]; exact h⟩

theorem diagonal_borel (p : Polish M Y d c R) :
    (metricSquare M Y d).Borel ((metricSquare M Y d).test (diagonal M Y)) := by
  let B := metricSquare M Y d
  have t : Test B (fun z => ¬ M.mem z (diagonal M Y)) := by
    apply test_open ((V.root M).mem (V.const _)).neg
    intro z h
    have l : z.1.val ≠ z.2.val := fun e => h ((diagonal_iff z.1.property _).mpr e)
    obtain ⟨n,b⟩ := not_forall.mp (mt (p.dense.2.2.2.1 _ _ z.1.property z.2.property) l)
    refine ⟨S n,fun w s u => ?_⟩
    have e := (diagonal_iff w.1.property w.2.val).mp u
    exact b (p.dense.2.2.2.2 n _ _ _ z.1.property z.2.property w.1.property s.1
      (Eq.mpr (congrArg (Close M d (S n) z.2.val) e) s.2))
  exact (t.neg.congr (Q:=fun z => M.mem z (diagonal M Y)) fun _ => not_not).borel

theorem diagonal_rel (M : Model.{u}) (Y : M.obj) : EqRel M Y (diagonal M Y) :=
  ⟨fun _ u => (diagonal_iff u _).mpr rfl,
   fun _ _ u v h => (diagonal_iff v _).mpr ((diagonal_iff u _).mp h).symm,
   fun _ _ _ u v _ h k => (diagonal_iff u _).mpr
    (((diagonal_iff u _).mp h).trans ((diagonal_iff v _).mp k))⟩

theorem diagonal_count (h : M.mem x Y) : CountableAt M Y (diagonal M Y) x := by
  obtain ⟨a,b⟩ := tab_spec M.omega (V.const x)
  refine ⟨_,a,fun y => ?_⟩
  rw [diagonal_iff h]
  constructor
  · rintro ⟨_,rfl⟩
    exact ⟨0,b _ (0 : N M).ok⟩
  · rintro ⟨i,rfl⟩
    rw [b _ i.ok]
    exact ⟨h,rfl⟩

def hold (M : Model.{u}) (X E I : M.obj) :=
  tab M M.omega fun i => if M.mem i I then diagonal M (read M X i) else read M E i

theorem hold_spec (M : Model.{u}) (X E I : M.obj) :
    On M M.omega (hold M X E I) ∧ ∀ i, M.mem i M.omega →
      read M (hold M X E I) i = if M.mem i I then diagonal M (read M X i) else read M E i :=
  tab_spec M.omega (V.ite ((V.root M).mem (V.const I))
    (diagonalV ((V.const X).rd (V.root M))) ((V.const E).rd (V.root M)))

theorem CBER.holdHead (h : CBER M X Dm C R E) (I : M.obj) :
    CBER M X Dm C R (hold M X E I) := by
  have r := hold_spec M X E I
  refine ⟨h.codes,⟨h.family.1,r.1,fun i a => ?_⟩,fun i => ?_,fun i x hx => ?_⟩
  · rw [r.2 i a]
    split
    · exact diagonal_rel _ _
    exact h.family.2.2 _ a
  · dsimp only
    rw [r.2 i.v i.ok]
    split
    · exact diagonal_borel (h.codes.atCoord i)
    exact h.borel i
  · rw [r.2 i.v i.ok]
    split
    · exact diagonal_count hx
    exact h.countable i x hx

theorem hold_eq (h : CBER M X Dm C R E) (a : M.sub I K) (k : M.sub K M.omega)
    (u : M.mem x (Part M X K)) (v : M.mem y (Part M X K)) :
    q M X (hold M X E I) K x = q M X (hold M X E I) K y ↔
      q M X E K x = q M X E K y ∧ rest M I x = rest M I y := by
  rw [q_eq (h.holdHead I).family k u v,q_eq h.family k u v]
  have r := (hold_spec M X E I).2
  have s := ((mem_part _ _ _ _).mp u).2
  constructor
  · intro l
    have e (i) (hi : M.mem i I) : read M x i = read M y i := by
      have b := l i (a i hi)
      rwa [r i (k i (a i hi)),ite_eq_left hi,diagonal_iff (s i (a i hi))] at b
    constructor
    · intro i hi
      by_cases t : M.mem i I
      · rw [← e i t]
        exact (h.family.2.2 i (k _ hi)).1 _ (s _ hi)
      have b := l i hi
      rwa [r i (k i hi),ite_eq_right t] at b
    apply On.ext (rest_spec _ _ _).1 (rest_spec _ _ _).1
    intro i hi
    rw [(rest_spec _ _ _).2 i hi,(rest_spec _ _ _).2 i hi,e i hi]
  · rintro ⟨b,e⟩ i hi
    rw [r i (k i hi)]
    by_cases t : M.mem i I
    · rw [ite_eq_left t,diagonal_iff (s i hi),← (rest_spec M I x).2 i t,e,(rest_spec _ _ _).2 i t]
    rw [ite_eq_right t]
    exact b _ hi

end IU8101.FO
