import SharpActualEMCrossHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U W N A P C : V.obj} {w : Nat → V.obj}

-- Transitive operation formulas from SharpActualEMHullClosure.
private def crossOpIff (p r : Formula) : Formula := emAnd (.imp p r) (.imp r p)

private theorem crossOpExSat (U : V.obj) (v : Nat → V.obj) (p : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (emEx p) ↔
      ∃ x, V.mem x U ∧ sharpClassSat V.mem (fun z => V.mem z U) (push x v) p := by
  change (¬ ∀ x, V.mem x U → ¬ sharpClassSat V.mem (fun z => V.mem z U) (push x v) p) ↔ _
  exact ⟨fun h => Classical.byContradiction fun k => h fun x xu e => k ⟨x,xu,e⟩,
    fun ⟨x,xu,e⟩ h => h x xu e⟩

private theorem crossOpAndSat (U : V.obj) (v : Nat → V.obj) (p r : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U) v (emAnd p r) ↔
      sharpClassSat V.mem (fun z => V.mem z U) v p ∧
      sharpClassSat V.mem (fun z => V.mem z U) v r := by
  classical
  simp only [emAnd,sharpClassSat,imp_false,not_imp,Classical.not_not]

/-- Equality to a prescribed member of U can be read by comparing
membership on U alone. Both directions use transitivity. -/
private theorem crossOpExt (tr : V.isTrans U) (v : Nat → V.obj) (i : Nat)
    (f : Formula) {x : V.obj} (vu : V.mem (v i) U) (xu : V.mem x U)
    (row : ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun u => V.mem u U) (push z v) f ↔ V.mem z x)) :
    sharpClassSat V.mem (fun u => V.mem u U) v (.all (crossOpIff (.mem 0 (i+1)) f)) ↔ v i = x := by
  change (∀ z, V.mem z U → sharpClassSat V.mem (fun u => V.mem u U) (push z v)
    (emAnd _ _)) ↔ _
  simp only [crossOpAndSat,sharpClassSat,push]
  constructor
  · intro h
    apply V.laws.ext
    intro z
    constructor
    · intro zv
      have zu := tr _ vu _ zv
      exact (row z zu).mp ((h z zu).1 zv)
    · intro zx
      have zu := tr _ xu _ zx
      exact (h z zu).2 ((row z zu).mpr zx)
  · intro eq z zu
    rw [eq]
    exact ⟨(row z zu).mpr,(row z zu).mp⟩

private def crossOpPair (i j k : Nat) : Formula :=
  .all (crossOpIff (.mem 0 (i+1)) (.imp (.imp (.eq 0 (j+1)) .bot) (.eq 0 (k+1))))

private theorem crossOpPairSat (tr : V.isTrans U) (uc : SharpEMMountClosure V U)
    (v : Nat → V.obj) (i j k : Nat) (iu : V.mem (v i) U)
    (ju : V.mem (v j) U) (ku : V.mem (v k) U) :
    sharpClassSat V.mem (fun u => V.mem u U) v (crossOpPair i j k) ↔
      v i = V.pair (v j) (v k) := by
  unfold crossOpPair
  refine crossOpExt tr v i _ iu (uc.pair _ _ ju ku) ?_
  intro z _
  rw [V.laws.pair_spec]
  change ((z ≠ v j) → z = v k) ↔ _
  constructor
  · intro h
    by_cases e : z = v j
    · exact .inl e
    · exact .inr (h e)
  · exact fun h ne => h.elim (fun e => (ne e).elim) id

private def crossOpOrdered (i j k : Nat) : Formula :=
  emEx (emEx (emAnd (crossOpPair 1 (j+2) (j+2))
    (emAnd (crossOpPair 0 (j+2) (k+2)) (crossOpPair (i+2) 1 0))))

private theorem crossOpOrderedSat (tr : V.isTrans U) (uc : SharpEMMountClosure V U)
    (v : Nat → V.obj) (i j k : Nat) (iu : V.mem (v i) U)
    (ju : V.mem (v j) U) (ku : V.mem (v k) U) :
    sharpClassSat V.mem (fun u => V.mem u U) v (crossOpOrdered i j k) ↔
      v i = V.ordered (v j) (v k) := by
  unfold crossOpOrdered
  simp only [crossOpExSat,crossOpAndSat]
  have read (a b : V.obj) (au : V.mem a U) (bu : V.mem b U) :=
    and_congr (crossOpPairSat tr uc (push b (push a v)) 1 (j+2) (j+2) au ju ju)
      (and_congr (crossOpPairSat tr uc (push b (push a v)) 0 (j+2) (k+2) bu ju ku)
        (crossOpPairSat tr uc (push b (push a v)) (i+2) 1 0 iu au bu))
  constructor
  · rintro ⟨a,au,b,bu,h⟩
    have eq : a = V.pair (v j) (v j) ∧ b = V.pair (v j) (v k) ∧
        v i = V.pair a b := (read _ _ au bu).mp h
    exact eq.2.2.trans ((congrArg (fun a' => V.pair a' b) eq.1).trans
      (congrArg (V.pair (V.pair (v j) (v j))) eq.2.1))
  · intro h
    have au := uc.pair _ _ ju ju
    have bu := uc.pair _ _ ju ku
    exact ⟨_,au,_,bu,(read _ _ au bu).mpr ⟨rfl,rfl,h⟩⟩

private def crossOpUnion : Formula :=
  .all (crossOpIff (.mem 0 1) (emEx (emAnd (.mem 0 3) (.mem 1 0))))

private theorem crossOpUnionSat (tr : V.isTrans U) (uc : SharpEMMountClosure V U)
    {x y : V.obj} (xu : V.mem x U) (yu : V.mem y U) :
    sharpClassSat V.mem (fun u => V.mem u U) (push y (V.env x)) crossOpUnion ↔
      y = V.sUnion x := by
  unfold crossOpUnion
  refine crossOpExt tr (push y (V.env x)) 0 _ yu (uc.sUnion _ xu) ?_
  intro z _
  rw [V.laws.union_spec,crossOpExSat]
  simp only [crossOpAndSat,sharpClassSat,push,env]
  exact ⟨fun ⟨a,_,ax,za⟩ => ⟨a,ax,za⟩,fun ⟨a,ax,za⟩ => ⟨a,tr _ xu _ ax,ax,za⟩⟩

/-- With slots L, b, omega, empty, test membership in the graph
constant at the empty set on the part of omega outside b. -/
private def crossOpTail : Formula :=
  .all (crossOpIff (.mem 0 1)
    (emEx (emAnd (.mem 0 4) (emAnd (.imp (.mem 0 3) .bot) (crossOpOrdered 1 0 5)))))

private theorem crossOpTailSat (tr : V.isTrans U) (uc : SharpEMMountClosure V U)
    (wu : V.mem V.omega U) {b L y : V.obj} (lu : V.mem L U) (yu : V.mem y U)
    (rl : ∀ z, V.mem z L ↔ ∃ i, V.mem i V.omega ∧ ¬ V.mem i b ∧ z = V.ordered i V.empty) :
    sharpClassSat V.mem (fun u => V.mem u U)
      (push y (push b (push V.omega (V.env V.empty)))) crossOpTail ↔ y = L := by
  let v := push y (push b (push V.omega (V.env V.empty)))
  have eu := tr _ wu _ V.laws.infinity.1.1
  unfold crossOpTail
  refine crossOpExt tr v 0 _ yu lu ?_
  intro z zu
  rw [rl,crossOpExSat]
  simp only [crossOpAndSat]
  constructor
  · rintro ⟨i,iu,iw,nb,h⟩
    exact ⟨i,iw,nb,(crossOpOrderedSat tr uc (push i (push z v)) 1 0 5 zu iu eu).mp h⟩
  · rintro ⟨i,iw,nb,h⟩
    have iu := tr _ wu _ iw
    exact ⟨i,iu,iw,nb,(crossOpOrderedSat tr uc (push i (push z v)) 1 0 5 zu iu eu).mpr h⟩

private theorem crossOpShort (h : SharpEMCrossHull V U W N)
    {x} (xu : V.mem x U) (xw : V.mem x W) (v : Nat → V.obj)
    (vn : ∀ n, V.mem (v n) N) (pad : ∀ n, v (n+3) = v 3) (φ : Formula)
    (left : sharpEMCrossUnique V U x v φ) (right : sharpEMCrossUnique V W x v φ) :
    V.mem x N := by
  have slots : push (v 0) (push (v 1) (push (v 2) (V.env (v 3)))) = v := by
    funext n
    rcases n with _|_|_|n
    · rfl
    · rfl
    · rfl
    · exact (pad n).symm
  exact h.closed x _ _ _ _ xu xw (vn 0) (vn 1) (vn 2) (vn 3) φ
    (slots.symm ▸ left) (slots.symm ▸ right)

/-- Closure is internal to V, so the induction includes all of its naturals. -/
theorem sharp_actual_em_cross_omega (h : SharpEMCrossHull V U W N)
    (du : SharpEMNameDomain V A w U) (dw : SharpEMNameDomain V A w W) (an : V.mem A N) :
    V.sub V.omega N ∧ V.mem V.omega N := by
  have wn := crossOpShort h du.omega dw.omega (V.env A) (fun _ => an)
    (fun _ => rfl) sharpEMOmegaFormula
    (fun _ yu => sharp_actual_em_omega_formula du.tr du.omega yu _)
    (fun _ yw => sharp_actual_em_omega_formula dw.tr dw.omega yw _)
  have un (n) (nw : V.mem n V.omega) := du.tr _ du.omega _ nw
  have wn' (n) (nw : V.mem n V.omega) := dw.tr _ dw.omega _ nw
  have en := crossOpShort h (un _ V.laws.infinity.1.1) (wn' _ V.laws.infinity.1.1)
    (V.env A) (fun _ => an) (fun _ => rfl) sharpEMEmptyFormula
    (fun _ yu => sharp_actual_em_empty_formula du.tr yu _)
    (fun _ yw => sharp_actual_em_empty_formula dw.tr yw _)
  refine ⟨?_,wn⟩
  apply V.induct (V.env N) (fun s => V.mem (s 0) (s 1)) (by int16410) en
  intro n nw nn
  have sw := V.laws.infinity.1.2 _ nw
  exact crossOpShort h (un _ sw) (wn' _ sw) (V.env n) (fun _ => nn)
    (fun _ => rfl) sharpEMSuccFormula
    (fun _ yu => sharp_actual_em_succ_formula du.tr yu (un _ nw) (V.env n))
    (fun _ yw => sharp_actual_em_succ_formula dw.tr yw (wn' _ nw) (V.env n))

/-- The operation formulas are absolute in both transitive carriers.
The two tail witnesses coincide by ambient extensionality. -/
theorem sharp_actual_em_cross_closure (h : SharpEMCrossHull V U W N)
    (du : SharpEMNameDomain V A w U) (dw : SharpEMNameDomain V A w W)
    (nat : V.sub V.omega N) (wn : V.mem V.omega N) : SharpEMMountClosure V N := by
  constructor
  · intro x y xn yn
    let v := push x (V.env y)
    have vn (n) : V.mem (v n) N := by
      cases n
      · exact xn
      · exact yn
    have xu := h.left _ xn
    have yu := h.left _ yn
    have xw := h.right _ xn
    have yw := h.right _ yn
    exact crossOpShort h (du.cl.pair _ _ xu yu) (dw.cl.pair _ _ xw yw) v vn
      (fun _ => rfl) (crossOpPair 0 1 2)
      (fun z zu => crossOpPairSat du.tr du.cl (push z v) 0 1 2 zu xu yu)
      (fun z zw => crossOpPairSat dw.tr dw.cl (push z v) 0 1 2 zw xw yw)
  · intro x xn
    have xu := h.left _ xn
    have xw := h.right _ xn
    exact crossOpShort h (du.cl.sUnion _ xu) (dw.cl.sUnion _ xw)
      (V.env x) (fun _ => xn) (fun _ => rfl) crossOpUnion
      (fun _ zu => crossOpUnionSat du.tr du.cl xu zu)
      (fun _ zw => crossOpUnionSat dw.tr dw.cl xw zw)
  · intro b bw
    obtain ⟨L,lu,rl⟩ := du.cl.tail b bw
    obtain ⟨M,mw,rm⟩ := dw.cl.tail b bw
    have eq := V.laws.ext L M fun z => (rl z).trans (rm z).symm
    have lw : V.mem L W := eq.symm ▸ mw
    let v := push b (push V.omega (V.env V.empty))
    have vn (n) : V.mem (v n) N := by
      rcases n with _|_|n
      · exact nat _ bw
      · exact wn
      · exact nat _ V.laws.infinity.1.1
    exact ⟨L,crossOpShort h lu lw v vn (fun _ => rfl) crossOpTail
      (fun _ zu => crossOpTailSat du.tr du.cl du.omega lu zu rl)
      (fun _ zw => crossOpTailSat dw.tr dw.cl dw.omega lw zw rl),rl⟩

/-- Every padded code is in the common hull. Each table entry is a
subset of a bounded square and the two maps have eventually empty tails. -/
theorem sharp_actual_em_cross_codes (cl : SharpEMMountClosure V N) (nat : V.sub V.omega N)
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P C) : V.sub C N := by
  have ordered {x y} (xn : V.mem x N) (yn : V.mem y N) : V.mem (V.ordered x y) N :=
    cl.pair _ _ (cl.pair _ _ xn xn) (cl.pair _ _ xn yn)
  intro c cc
  obtain ⟨e,k,i,em,km,io,rfl,_,_,b,bo,small,tail⟩ := (stock _).mp cc
  have key := sharp_actual_em_hull_padded_map cl nat bo km (fun j jo => nat _ (km.2 _ jo).1) tail
  have bounds (t : V.obj) (to' : V.mem t V.omega) (z : V.obj) (zy : V.mem z (V.app e t)) :
      V.mem t (sharpTag V 8) ∧ ∃ u v, V.mem u b ∧ V.mem v b ∧ z = V.ordered u v := by
    obtain ⟨u,v,_,_,rfl⟩ := (p z).mp ((V.laws.power_spec _ _).mp (em.2 _ to').1 _ zy)
    obtain ⟨t8,ub,vb⟩ := small t u v ⟨_,(em.2 _ to').2,zy⟩
    exact ⟨t8,u,v,ub,vb,rfl⟩
  have rows (t : V.obj) (to' : V.mem t V.omega) : V.mem (V.app e t) N :=
    sharp_actual_em_hull_square cl nat bo (fun z zy => (bounds _ to' z zy).2)
  have etail (t : V.obj) (to' : V.mem t V.omega) (large : ¬ V.mem t (sharpTag V 8)) :
      V.atPair e t V.empty := by
    have eq := V.laws.ext (V.app e t) V.empty fun z =>
      ⟨fun zy => (large (bounds _ to' z zy).1).elim,fun h => (V.laws.empty_spec _ h).elim⟩
    exact eq ▸ (em.2 _ to').2
  have tab := sharp_actual_em_hull_padded_map cl nat (emCompiler_sharp_tag_natural V 8) em rows etail
  exact ordered (ordered tab key) (nat _ io)

theorem sharp_actual_em_cross_ops (h : SharpEMCrossHull V U W N)
    (du : SharpEMNameDomain V A w U) (dw : SharpEMNameDomain V A w W) (an : V.mem A N) :
    V.sub V.omega N ∧ V.mem V.omega N ∧ SharpEMMountClosure V N ∧
      ∀ P C, V.Product V.omega V.omega P → sharpEMPaddedCodes V P C → V.sub C N := by
  obtain ⟨nat,wn⟩ := sharp_actual_em_cross_omega h du dw an
  have cl := sharp_actual_em_cross_closure h du dw nat wn
  exact ⟨nat,wn,cl,fun _ _ => sharp_actual_em_cross_codes cl nat⟩

end IU13B2.Dyadic.InternalTree.Loom
