import DouchaSlimStateMove16410

/-! A bounded internal history whose admissibility and transition
relations are actual model sets. No external recursion on model ω. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 41000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

def IndexedMove (M : ZFCModel.{0}) (edge i x y : M.obj) : Prop :=
  ∃ a, a = M.ordered i x ∧ M.atPair edge a y

theorem dIndexedMove (M : ZFCModel.{0}) (edge i x y : Nat) :
    M.D (fun e => IndexedMove M (e edge) (e i) (e x) (e y)) := by
  unfold IndexedMove
  repeat first | apply D.some | apply D.orderedEq | apply D.atPair | apply D.both

def RawSweepRun (M : ZFCModel.{0}) (S good edge z0 first len top history : M.obj) : Prop :=
  top = M.succ len ∧ M.Map history top S ∧ M.atPair history z0 first ∧
  (∀ i x, M.mem i top → M.atPair history i x → M.atPair good i x) ∧
  ∀ i j x y, M.mem i len → j = M.succ i →
    M.atPair history i x → M.atPair history j y → IndexedMove M edge i x y

theorem dRawSweepRun (M : ZFCModel.{0}) (S good edge z0 first len top history : Nat) :
    M.D (fun e => RawSweepRun M (e S) (e good) (e edge) (e z0) (e first) (e len) (e top) (e history)) := by
  unfold RawSweepRun
  repeat first | apply dIndexedMove | apply D.succEq | apply D.graph | apply D.atPair |
    apply D.atom | apply D.both | apply D.every | apply D.imp

structure SweepRun (M : ZFCModel.{0}) (S good edge first len history : M.obj) : Prop where
  map : M.Map history (M.succ len) S
  start : M.app history M.empty = first
  stays : ∀ i, M.mem i (M.succ len) → M.atPair good i (M.app history i)
  step : ∀ i, M.mem i len → IndexedMove M edge i (M.app history i) (M.app history (M.succ i))

theorem raw_sweep_run_iff {S good edge first len top history : M.obj} (hn : M.mem len M.omega)
    (eq : top = M.succ len) :
    RawSweepRun M S good edge M.empty first len top history ↔ SweepRun M S good edge first len history := by
  subst top
  constructor
  · rintro ⟨_,F,start,good',next⟩
    exact ⟨F,map_at F start,fun i hi => good' i _ hi (F.2 _ hi).2,
      fun i hi => next _ _ _ _ hi rfl (F.2 _ ((M.mem_succ _ _).mpr (.inl hi))).2
        (F.2 _ (budget_succ_in_prefix hn hi)).2⟩
  · rintro ⟨F,start,good',next⟩
    refine ⟨rfl,F,start ▸ (F.2 _ (collapse_zero_bound hn)).2,?_,?_⟩
    · intro i x hi hit
      exact map_at F hit ▸ good' i hi
    · rintro i _ x y hi rfl hit hit'
      exact (map_at F hit) ▸ (map_at F hit') ▸ next i hi

/-- Actual internal graph of all stages reached by any finite step
schedule that is serial on its good state relation. -/
theorem internal_serial_sweep_run {S good edge first len : M.obj}
    (hn : M.mem len M.omega) (start : M.mem first S) (good0 : M.atPair good M.empty first)
    (serial : ∀ i x, M.mem i len → M.mem x S → M.atPair good i x →
      ∃ y, M.mem y S ∧ M.atPair good (M.succ i) y ∧ IndexedMove M edge i x y) :
    ∃ history, SweepRun M S good edge first len history := by
  let env := push len (push S (push good (push edge (push M.empty (M.env first)))))
  have all : ∀ j, M.mem j M.omega → M.mem j (M.succ len) →
      ∃ top history, RawSweepRun M S good edge M.empty first j top history := by
    have internal : ∀ j, M.mem j M.omega → (∃ top, top = M.succ len ∧ M.mem j top) →
        ∃ top history, RawSweepRun M S good edge M.empty first j top history := by
      refine M.induct env
        (fun e => (∃ top, top = M.succ (e 1) ∧ M.mem (e 0) top) →
          ∃ top history, RawSweepRun M (e 2) (e 3) (e 4) (e 5) (e 6) (e 0) top history)
        (((D.succEq M 0 2).both (D.atom M 1 0)).some.imp
          ((dRawSweepRun M 4 5 6 7 8 2 1 0).some.some)) ?_ ?_
      · intro _
        obtain ⟨h,H,_,hr⟩ := append_map (empty_map S) start
        have base : SweepRun M S good edge first M.empty h := by
          refine ⟨H,map_at H hr,?_,fun i bad => (M.laws.empty_spec i bad).elim⟩
          intro i hi
          have eq := ((M.mem_succ _ _).mp hi).elim (fun bad => (M.laws.empty_spec _ bad).elim) id
          subst i
          exact (map_at H hr).symm ▸ good0
        exact ⟨M.one,h,(raw_sweep_run_iff M.laws.infinity.1.1 rfl).mpr base⟩
      · rintro j jw ih ⟨_,rfl,sj⟩
        change M.mem (M.succ j) (M.succ len) at sj
        have jn := insertion_predecessor_row hn sj
        obtain ⟨top,h,H⟩ := ih ⟨M.succ len,rfl,(M.mem_succ _ _).mpr (.inl jn)⟩
        change RawSweepRun M S good edge M.empty first j top h at H
        have old := (raw_sweep_run_iff jw H.1).mp H
        have lastJ : M.mem j (M.succ j) := (M.mem_succ _ _).mpr (.inr rfl)
        obtain ⟨y,yS,yGood,step⟩ := serial j _ jn (old.map.2 _ lastJ).1 (old.stays _ lastJ)
        obtain ⟨h',J,pre,hy⟩ := append_map old.map yS
        have keep (i : M.obj) (hi : M.mem i (M.succ j)) : M.app h' i = M.app h i :=
          map_at J (pre _ _ (old.map.2 _ hi).2)
        have succw := M.laws.infinity.1.2 _ jw
        have atY := map_at J hy
        have actual : SweepRun M S good edge first (M.succ j) h' := by
          refine ⟨J,(keep _ (collapse_zero_bound jw)).trans old.start,?_,?_⟩
          · intro i hi
            rcases (M.mem_succ _ _).mp hi with ip|e
            · rw [keep i ip]
              exact old.stays _ ip
            · subst i
              exact atY.symm ▸ yGood
          · intro i ip
            rcases (M.mem_succ _ _).mp ip with iq|eq
            · rw [keep i ip,keep _ (budget_succ_in_prefix jw iq)]
              exact old.step _ iq
            · subst i
              rw [keep _ lastJ,atY]
              exact step
        exact ⟨_,h',(raw_sweep_run_iff succw rfl).mpr actual⟩
    exact fun j jw hJ => internal j jw ⟨M.succ len,rfl,hJ⟩
  obtain ⟨top,h,r⟩ := all len hn ((M.mem_succ _ _).mpr (.inr rfl))
  exact ⟨h,(raw_sweep_run_iff hn r.1).mp r⟩

end IU16410.DouchaMixed

