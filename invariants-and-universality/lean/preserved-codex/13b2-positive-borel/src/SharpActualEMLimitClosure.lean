import SharpActualEMMountClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U F a b Y W : V.obj}

/-- A finite formula uses only finitely many entries of an arbitrary
external environment. Fill those entries in one actual assignment. -/
theorem sharp_actual_em_step_def_row (step : sharpMarkedDefBase V A Y W)
    (v : Nat → V.obj) (vy : ∀ n, V.mem (v n) Y) (p : Formula) :
    ∃ X, V.mem X W ∧ ∀ z, V.mem z X ↔ V.mem z Y ∧
      sharpClassSat V.mem (fun u => V.mem u Y) (push z v) p := by
  rcases step with ⟨e,_⟩|⟨_,literal⟩
  · exact (nonempty_set (vy 0) e).elim
  obtain ⟨k,read⟩ := sharp_actual_em_formula_slots V p
  obtain ⟨g,gm,ag⟩ := sharp_actual_em_fill_slots k v vy
  obtain ⟨X,xw,row⟩ := sharp_em_ordinary_def_row literal p gm
  refine ⟨X,xw,fun z => (row z).trans (and_congr Iff.rfl (read Y _ _ ?_))⟩
  intro i hi
  cases i with
  | zero => rfl
  | succ n => exact ag n (by omega)

/-- The next stage is still strictly inside the very same limit history. -/
theorem sharp_actual_em_limit_next (oa : V.Ordinal a)
    (lim : ¬ ∃ i, V.mem i a ∧ a = V.succ i)
    (hist : relativeHistory V (sharpMarkedDefBase V A) a F) (last : V.atPair F a U)
    (ba : V.mem b a) (by' : V.atPair F b Y) :
    ∃ W, V.mem (V.succ b) a ∧ V.atPair F (V.succ b) W ∧
      sharpMarkedDefBase V A Y W ∧ V.sub W U := by
  have sa : V.mem (V.succ b) a :=
    (sharp_em_succ_le (ord_mem oa ba) oa ba).elim (fun e => (lim ⟨b,ba,e.symm⟩).elim) id
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  have sw := (m.2 _ ((V.mem_succ _ _).mpr (.inl sa))).2
  have step := (rule _ _ sw).1 _ _ ((V.mem_succ _ _).mpr (.inr rfl)) rfl by'
  exact ⟨_,sa,sw,step,fun _ u => ((rule _ _ last).2 lim _).mpr ⟨_,_,sa,sw,u⟩⟩

theorem sharp_actual_em_limit_def_row (oa : V.Ordinal a)
    (lim : ¬ ∃ i, V.mem i a ∧ a = V.succ i)
    (hist : relativeHistory V (sharpMarkedDefBase V A) a F) (last : V.atPair F a U)
    (ba : V.mem b a) (by' : V.atPair F b Y)
    (v : Nat → V.obj) (vy : ∀ n, V.mem (v n) Y) (p : Formula) :
    ∃ X, V.mem X U ∧ ∀ z, V.mem z X ↔ V.mem z Y ∧
      sharpClassSat V.mem (fun u => V.mem u Y) (push z v) p := by
  obtain ⟨_,_,_,step,sub⟩ := sharp_actual_em_limit_next oa lim hist last ba by'
  obtain ⟨X,xw,row⟩ := sharp_actual_em_step_def_row step v vy p
  exact ⟨X,sub _ xw,row⟩

private theorem emLimitEx (U : V.obj) (v : Nat → V.obj) (p : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (emEx p) ↔
      ∃ x, V.mem x U ∧ sharpClassSat V.mem (fun z => V.mem z U) (push x v) p := by
  change (¬ ∀ x, V.mem x U → ¬ sharpClassSat V.mem (fun z => V.mem z U) (push x v) p) ↔ _
  exact ⟨fun h => Classical.byContradiction fun k => h fun x xu e => k ⟨x,xu,e⟩,
    fun ⟨x,xu,e⟩ h => h x xu e⟩

private theorem emLimitAnd (U : V.obj) (v : Nat → V.obj) (p r : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (emAnd p r) ↔
      sharpClassSat V.mem (fun z => V.mem z U) v p ∧
      sharpClassSat V.mem (fun z => V.mem z U) v r := by
  classical
  simp only [emAnd,sharpClassSat,imp_false,not_imp,Classical.not_not]

private theorem emLimitOr (U : V.obj) (v : Nat → V.obj) (p r : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (sharpEMOrdOr p r) ↔
      sharpClassSat V.mem (fun z => V.mem z U) v p ∨
      sharpClassSat V.mem (fun z => V.mem z U) v r := by
  change (¬ sharpClassSat V.mem (fun z => V.mem z U) v p →
    sharpClassSat V.mem (fun z => V.mem z U) v r) ↔ _
  constructor
  · intro h
    exact (Classical.em _).elim Or.inl (fun no => .inr (h no))
  · exact fun h no => h.elim (fun a => (no a).elim) id

theorem sharp_actual_em_step_pair (step : sharpMarkedDefBase V A Y W)
    {x y : V.obj} (xy : V.mem x Y) (yy : V.mem y Y) : V.mem (V.pair x y) W := by
  let v := push x (V.env y)
  have vy (n : Nat) : V.mem (v n) Y := by
    cases n
    · exact xy
    · exact yy
  obtain ⟨X,xw,row⟩ := sharp_actual_em_step_def_row step v vy (sharpEMOrdOr (.eq 0 1) (.eq 0 2))
  have eq : X = V.pair x y := by
    apply V.laws.ext
    intro z
    rw [row,emLimitOr,V.laws.pair_spec]
    change (V.mem z Y ∧ (z = x ∨ z = y)) ↔ _
    exact ⟨And.right,fun h => ⟨h.elim (fun e => e.symm ▸ xy) (fun e => e.symm ▸ yy),h⟩⟩
  exact eq ▸ xw

theorem sharp_actual_em_step_union (step : sharpMarkedDefBase V A Y W)
    (tr : V.isTrans Y) {x : V.obj} (xy : V.mem x Y) : V.mem (V.sUnion x) W := by
  obtain ⟨X,xw,row⟩ := sharp_actual_em_step_def_row step (V.env x) (fun _ => xy)
    (emEx (emAnd (.mem 0 2) (.mem 1 0)))
  have eq : X = V.sUnion x := by
    apply V.laws.ext
    intro z
    rw [row,emLimitEx,V.laws.union_spec]
    simp only [emLimitAnd,sharpClassSat,push,env]
    constructor
    · rintro ⟨_,u,_,ux,zu⟩
      exact ⟨u,ux,zu⟩
    · rintro ⟨u,ux,zu⟩
      have uy := tr _ xy _ ux
      exact ⟨tr _ uy _ zu,u,uy,ux,zu⟩
  exact eq ▸ xw

/-- The candidate pair and both of its entries are in the testing stage.
No closure of the stage under arbitrary pairing is required. -/
private def emLimitPair (i j k : Nat) : Formula :=
  let p := Formula.mem 0 (i+1)
  let r := sharpEMOrdOr (.eq 0 (j+1)) (.eq 0 (k+1))
  .all (emAnd (.imp p r) (.imp r p))

private theorem emLimitPairSat (tr : V.isTrans Y)
    (v : Nat → V.obj) (i j k : Nat) (iu : V.mem (v i) Y)
    (ju : V.mem (v j) Y) (ku : V.mem (v k) Y) :
    sharpClassSat V.mem (fun u => V.mem u Y) v (emLimitPair i j k) ↔
      v i = V.pair (v j) (v k) := by
  have read (z : V.obj) :
      sharpClassSat V.mem (fun u => V.mem u Y) (push z v)
        (sharpEMOrdOr (.eq 0 (j+1)) (.eq 0 (k+1))) ↔ V.mem z (V.pair (v j) (v k)) :=
    (emLimitOr _ _ _ _).trans (V.laws.pair_spec _ _ _).symm
  unfold emLimitPair
  change (∀ z, V.mem z Y → sharpClassSat V.mem (fun u => V.mem u Y) (push z v)
    (emAnd _ _)) ↔ _
  simp only [emLimitAnd]
  constructor
  · intro h
    apply V.laws.ext
    intro z
    constructor
    · intro zi
      exact (read z).mp ((h z (tr _ iu _ zi)).1 zi)
    · intro zp
      have zy := ((V.laws.pair_spec _ _ _).mp zp).elim
        (fun e => e.symm ▸ ju) (fun e => e.symm ▸ ku)
      exact (h z zy).2 ((read z).mpr zp)
  · intro e z _
    have r : sharpClassSat V.mem (fun u => V.mem u Y) (push z v)
        (sharpEMOrdOr (.eq 0 (j+1)) (.eq 0 (k+1))) ↔ V.mem z (v i) := by
      rw [e]
      exact read z
    exact ⟨r.mpr,r.mp⟩

private def emLimitOrdered (i j k : Nat) : Formula :=
  emEx (emEx (emAnd (emLimitPair 1 (j+2) (j+2))
    (emAnd (emLimitPair 0 (j+2) (k+2)) (emLimitPair (i+2) 1 0))))

private theorem emLimitOrderedSat (tr : V.isTrans Y)
    (v : Nat → V.obj) (i j k : Nat) (iu : V.mem (v i) Y)
    (ju : V.mem (v j) Y) (ku : V.mem (v k) Y) :
    sharpClassSat V.mem (fun u => V.mem u Y) v (emLimitOrdered i j k) ↔
      v i = V.ordered (v j) (v k) := by
  unfold emLimitOrdered
  simp only [emLimitEx,emLimitAnd]
  have read (x y : V.obj) (xy : V.mem x Y) (yy : V.mem y Y) :=
    and_congr (emLimitPairSat tr (push y (push x v)) 1 (j+2) (j+2) xy ju ju)
      (and_congr (emLimitPairSat tr (push y (push x v)) 0 (j+2) (k+2) yy ju ku)
        (emLimitPairSat tr (push y (push x v)) (i+2) 1 0 iu xy yy))
  constructor
  · rintro ⟨x,xy,y,yy,h⟩
    have eq : x = V.pair (v j) (v j) ∧ y = V.pair (v j) (v k) ∧
        v i = V.pair x y := (read _ _ xy yy).mp h
    exact eq.2.2.trans ((congrArg (fun a' => V.pair a' y) eq.1).trans
      (congrArg (V.pair (V.pair (v j) (v j))) eq.2.1))
  · intro h
    have o : V.mem (V.pair (V.pair (v j) (v j)) (V.pair (v j) (v k))) Y := by
      rw [h] at iu
      exact iu
    have xy := tr _ o _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
    have yy := tr _ o _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact ⟨_,xy,_,yy,(read _ _ xy yy).mpr ⟨rfl,rfl,h⟩⟩

/-- Collect the tail in the next successor once every required ordered
pair lies in the testing domain. The variable b may be nonstandard. -/
theorem sharp_actual_em_step_tail (step : sharpMarkedDefBase V A Y W)
    (tr : V.isTrans Y) (wy : V.mem V.omega Y)
    (pairs : ∀ i, V.mem i V.omega → V.mem (V.ordered i V.empty) Y)
    (b : V.obj) (bw : V.mem b V.omega) :
    ∃ L, V.mem L W ∧ ∀ z, V.mem z L ↔
      ∃ i, V.mem i V.omega ∧ ¬ V.mem i b ∧ z = V.ordered i V.empty := by
  let v := push b (push V.omega (V.env V.empty))
  have ey := tr _ wy _ V.laws.infinity.1.1
  have vy (n : Nat) : V.mem (v n) Y := by
    rcases n with _|_|n
    · exact tr _ wy _ bw
    · exact wy
    · exact ey
  obtain ⟨L,lw,row⟩ := sharp_actual_em_step_def_row step v vy
    (emEx (emAnd (.mem 0 3) (emAnd (.imp (.mem 0 2) .bot) (emLimitOrdered 1 0 4))))
  refine ⟨L,lw,fun z => ?_⟩
  rw [row,emLimitEx]
  simp only [emLimitAnd]
  constructor
  · rintro ⟨zy,i,iy,iw,nb,h⟩
    exact ⟨i,iw,nb,(emLimitOrderedSat tr (push i (push z v)) 1 0 4 zy iy ey).mp h⟩
  · rintro ⟨i,iw,nb,rfl⟩
    have iy := tr _ wy _ iw
    have zy := pairs _ iw
    exact ⟨zy,i,iy,iw,nb,(emLimitOrderedSat tr (push i (push (V.ordered i V.empty) v))
      1 0 4 zy iy ey).mpr rfl⟩

/-- Closure in an actual marked limit follows from ordinary successor
rows inside this history. Starting from a stage containing omega, two
successors build the Kuratowski pairs and one more collects the tail. -/
theorem sharp_actual_em_limit_closure (oa : V.Ordinal a)
    (lim : ¬ ∃ i, V.mem i a ∧ a = V.succ i)
    (level : relativeLast V (sharpMarkedDefBase V A) a U) (wu : V.mem V.omega U) :
    SharpEMMountClosure V U := by
  obtain ⟨F,hist,last⟩ := level
  have stages := sharp_actual_em_history_stages oa hist
  have next := fun {i X} => sharp_actual_em_limit_next (b := i) (Y := X) oa lim hist last
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  have cover := (rule _ _ last).2 lim
  have st (i X : V.obj) (ia : V.mem i a) (ix : V.atPair F i X) :=
    stages i ((V.mem_succ _ _).mpr (.inl ia)) X ix
  constructor
  · intro x y xu yu
    obtain ⟨i,X,ia,ix,xx⟩ := (cover _).mp xu
    obtain ⟨j,Y,ja,jy,yy⟩ := (cover _).mp yu
    have common : ∃ k K, V.mem k a ∧ V.atPair F k K ∧ V.mem x K ∧ V.mem y K := by
      rcases oa.2.2 _ _ ia ja with ij|ij|ji
      · subst j
        exact ⟨i,Y,ia,jy,((map_at m ix).symm.trans (map_at m jy)) ▸ xx,yy⟩
      · exact ⟨j,Y,ja,jy,(st _ _ ja jy).2.1 _ _ ij ix _ xx,yy⟩
      · exact ⟨i,X,ia,ix,xx,(st _ _ ia ix).2.1 _ _ ji jy _ yy⟩
    obtain ⟨_,_,ka,kk,xk,yk⟩ := common
    obtain ⟨_,_,_,step,sub⟩ := next ka kk
    exact sub _ (sharp_actual_em_step_pair step xk yk)
  · intro x xu
    obtain ⟨i,X,ia,ix,xx⟩ := (cover _).mp xu
    obtain ⟨_,_,_,step,sub⟩ := next ia ix
    exact sub _ (sharp_actual_em_step_union step (st _ _ ia ix).1 xx)
  · intro b bw
    obtain ⟨i,X,ia,ix,wx⟩ := (cover _).mp wu
    obtain ⟨Y,ja,jy,p,_⟩ := next ia ix
    obtain ⟨Z,ka,kz,r,_⟩ := next ja jy
    obtain ⟨_,_,_,s,sub⟩ := next ka kz
    have xt := (st _ _ ia ix).1
    have wy := sharp_em_marked_def_base_contains_transitive p xt _ wx
    have wz := sharp_em_marked_def_base_contains_transitive r (st _ _ ja jy).1 _ wy
    have pairs (n : V.obj) (nw : V.mem n V.omega) : V.mem (V.ordered n V.empty) Z := by
      have nx := xt _ wx _ nw
      have ex := xt _ wx _ V.laws.infinity.1.1
      exact sharp_actual_em_step_pair r (sharp_actual_em_step_pair p nx nx)
        (sharp_actual_em_step_pair p nx ex)
    obtain ⟨L,lw,rl⟩ := sharp_actual_em_step_tail s (st _ _ ka kz).1 wz pairs b bw
    exact ⟨L,sub _ lw,rl⟩

end IU13B2.Dyadic.InternalTree.Loom
