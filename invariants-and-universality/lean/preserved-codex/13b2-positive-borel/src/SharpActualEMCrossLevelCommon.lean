import SharpActualEMCrossRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Uniformity over the ambient model as well as over its transitive carriers.
The carrier is never used as a parameter of the formula. -/
def emCrossCommon (P : ∀ M : ZFCModel.{0}, M.obj → (Nat → M.obj) → Prop) : Prop :=
  ∃ φ : Formula, ∀ (M : ZFCModel.{0}) U, M.isTrans U → ∀ s, (∀ n, M.mem (s n) U) →
    (sharpClassSat M.mem (fun x => M.mem x U) s φ ↔ P M U s)

namespace emCrossCommon
variable {P Q : ∀ M : ZFCModel.{0}, M.obj → (Nat → M.obj) → Prop}

theorem atom (i j : Nat) :
    emCrossCommon (fun M _ s => M.mem (s i) (s j)) := ⟨.mem i j,fun _ _ _ _ _ => Iff.rfl⟩
theorem equal (i j : Nat) :
    emCrossCommon (fun _ _ s => s i = s j) := ⟨.eq i j,fun _ _ _ _ _ => Iff.rfl⟩
theorem imp (hp : emCrossCommon P) (hq : emCrossCommon Q) :
    emCrossCommon (fun M U s => P M U s → Q M U s) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨.imp p q,fun M U tr s hs => imp_congr (hp M U tr s hs) (hq M U tr s hs)⟩
theorem neg (hp : emCrossCommon P) : emCrossCommon (fun M U s => ¬ P M U s) :=
  hp.imp (Q := fun _ _ _ => False) ⟨.bot,fun _ _ _ _ _ => Iff.rfl⟩
theorem congr (hp : emCrossCommon P)
    (he : ∀ (M : ZFCModel.{0}) U, M.isTrans U → ∀ s, (∀ n, M.mem (s n) U) → (P M U s ↔ Q M U s)) :
    emCrossCommon Q := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p,fun M U tr s hs => (hp M U tr s hs).trans (he M U tr s hs)⟩
theorem both (hp : emCrossCommon P) (hq : emCrossCommon Q) :
    emCrossCommon (fun M U s => P M U s ∧ Q M U s) := by
  apply (hp.imp hq.neg).neg.congr
  intro _ _ _ _ _
  exact ⟨fun h => ⟨Classical.byContradiction (fun n => h fun p _ => n p),
    Classical.byContradiction (fun n => h fun _ => n)⟩,fun h k => k h.1 h.2⟩
theorem either (hp : emCrossCommon P) (hq : emCrossCommon Q) :
    emCrossCommon (fun M U s => P M U s ∨ Q M U s) := by
  apply (hp.neg.imp hq).congr
  intro M U _ s _
  exact ⟨fun h => (Classical.em (P M U s)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩
theorem iff (hp : emCrossCommon P) (hq : emCrossCommon Q) :
    emCrossCommon (fun M U s => P M U s ↔ Q M U s) :=
  ((hp.imp hq).both (hq.imp hp)).congr fun _ _ _ _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

variable {R : ∀ M : ZFCModel.{0}, M.obj → (Nat → M.obj) → M.obj → Prop}

theorem every (h : emCrossCommon (fun M U s => R M U (fun i => s (i+1)) (s 0))) :
    emCrossCommon (fun M U s => ∀ x, M.mem x U → R M U s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.all p,fun M U tr s hs => forall_congr' fun x => imp_congr_right fun xu => ?_⟩
  exact hp M U tr (push x s) (fun n => by cases n with | zero => exact xu | succ i => exact hs i)

theorem some (h : emCrossCommon (fun M U s => R M U (fun i => s (i+1)) (s 0))) :
    emCrossCommon (fun M U s => ∃ x, M.mem x U ∧ R M U s x) := by
  apply (every (R := fun M U s x => ¬R M U s x) h.neg).neg.congr
  intro _ _ _ _ _
  exact ⟨fun n => Classical.byContradiction fun no => n fun x xu hx => no ⟨x,xu,hx⟩,
    fun ⟨x,xu,hx⟩ n => n x xu hx⟩

theorem allMem (i : Nat) (h : emCrossCommon (fun M U s => R M U (fun j => s (j+1)) (s 0))) :
    emCrossCommon (fun M U s => ∀ x, M.mem x (s i) → R M U s x) := by
  apply (every (R := fun M U s x => M.mem x (s i) → R M U s x) ((atom 0 (i+1)).imp h)).congr
  exact fun _ _ tr _ hs => ⟨fun k x hx => k x (tr _ (hs i) _ hx) hx,fun k x _ => k x⟩

theorem someMem (i : Nat) (h : emCrossCommon (fun M U s => R M U (fun j => s (j+1)) (s 0))) :
    emCrossCommon (fun M U s => ∃ x, M.mem x (s i) ∧ R M U s x) := by
  apply (some (R := fun M U s x => M.mem x (s i) ∧ R M U s x) ((atom 0 (i+1)).both h)).congr
  exact fun _ _ tr _ hs => ⟨fun ⟨x,_,t⟩ => ⟨x,t⟩,fun ⟨x,hx,r⟩ => ⟨x,tr _ (hs i) _ hx,hx,r⟩⟩

theorem pairEq (a b c : Nat) :
    emCrossCommon (fun M _ s => s a = M.pair (s b) (s c)) := by
  apply (every (R := fun M _ s z => M.mem z (s a) ↔ z = s b ∨ z = s c)
    ((atom 0 (a+1)).iff ((equal 0 (b+1)).either (equal 0 (c+1))))).congr
  intro M U tr s hs
  constructor
  · intro h
    apply M.laws.ext
    intro z
    rw [M.laws.pair_spec]
    constructor
    · exact fun hz => (h _ (tr _ (hs a) _ hz)).mp hz
    · rintro (rfl|rfl)
      · exact (h _ (hs b)).mpr (.inl rfl)
      · exact (h _ (hs c)).mpr (.inr rfl)
  · rintro e x _
    exact e.symm ▸ M.laws.pair_spec _ _ x

theorem orderedEq (a b c : Nat) :
    emCrossCommon (fun M _ s => s a = M.ordered (s b) (s c)) := by
  have h : emCrossCommon (fun M U s => ∃ u, M.mem u U ∧ ∃ v, M.mem v U ∧
      u = M.pair (s b) (s b) ∧ v = M.pair (s b) (s c) ∧ s a = M.pair u v) := by
    repeat first | apply pairEq | apply both | apply some
  apply h.congr
  intro M U tr s hs
  exact ⟨fun ⟨u,_,v,_,hu,hv,e⟩ => by subst u v; exact e,fun e => by
    have hu : M.mem (M.ordered (s b) (s c)) U := e ▸ hs a
    exact ⟨_,tr _ hu _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
      _,tr _ hu _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),rfl,rfl,e⟩⟩

theorem atPair (a b c : Nat) :
    emCrossCommon (fun M _ s => M.atPair (s a) (s b) (s c)) := by
  have h : emCrossCommon (fun M _ s => ∃ z, M.mem z (s a) ∧ z = M.ordered (s b) (s c)) := by
    apply someMem
    apply orderedEq
  exact h.congr fun _ _ _ _ _ => ⟨fun ⟨_,hz,rfl⟩ => hz,fun ht => ⟨_,ht,rfl⟩⟩

theorem tag (e t i j : Nat) :
    emCrossCommon (fun M _ s => sharpTagAt M (s e) (s t) (s i) (s j)) := by
  have h : emCrossCommon (fun M U s => ∃ x, M.mem x U ∧
      M.atPair (s e) (s t) x ∧ M.atPair x (s i) (s j)) := by
    repeat first | apply atPair | apply both | apply some
  exact h.congr fun _ _ tr _ hs => ⟨fun ⟨x,_,r⟩ => ⟨x,r⟩,fun ⟨x,a,b⟩ =>
    ⟨x,(emGD.parts tr (tr _ (hs e) _ a)).2,a,b⟩⟩

theorem emptyEq (a : Nat) :
    emCrossCommon (fun M _ s => s a = M.empty) := by
  apply (every (R := fun M _ s z => ¬ M.mem z (s a)) (atom 0 (a+1)).neg).congr
  intro M _ tr _ hs
  constructor
  · intro h
    exact M.laws.ext _ _ fun z => iff_of_false (fun hz => h _ (tr _ (hs a) _ hz) hz)
      (M.laws.empty_spec z)
  · intro eq z _ hz
    exact M.laws.empty_spec _ (eq ▸ hz)

theorem succEq (a b : Nat) :
    emCrossCommon (fun M _ s => s a = M.succ (s b)) := by
  apply (every (R := fun M _ s z => M.mem z (s a) ↔ M.mem z (s b) ∨ z = s b)
    ((atom 0 (a+1)).iff ((atom 0 (b+1)).either (equal 0 (b+1))))).congr
  intro M U tr s hs
  constructor
  · intro h
    apply M.laws.ext
    intro z
    rw [M.mem_succ]
    constructor
    · exact fun hz => (h _ (tr _ (hs a) _ hz)).mp hz
    · rintro (zb|rfl)
      · exact (h _ (tr _ (hs b) _ zb)).mpr (.inl zb)
      · exact (h _ (hs b)).mpr (.inr rfl)
  · rintro e x _
    exact e.symm ▸ M.mem_succ _ _

theorem numeral (n a : Nat) :
    emCrossCommon (fun M _ s => s a = sharpTag M n) := by
  induction n generalizing a with
  | zero => exact emptyEq a
  | succ n ih =>
    have h : emCrossCommon (fun M U s => ∃ x, M.mem x U ∧ x = sharpTag M n ∧ s a = M.succ x) := by
      apply some
      exact (ih 0).both (succEq (a+1) 0)
    apply h.congr
    intro M _ tr _ hs
    constructor
    · rintro ⟨_,_,rfl,e⟩
      exact e
    · intro e
      have hu : M.mem (M.succ (sharpTag M n)) _ := e ▸ hs a
      exact ⟨_,tr _ hu _ ((M.mem_succ _ _).mpr (.inr rfl)),rfl,e⟩

end emCrossCommon

macro "emCrossCommonD" : tactic => `(tactic|
  repeat first | apply emCrossCommon.atom | apply emCrossCommon.equal | apply emCrossCommon.atPair
               | apply emCrossCommon.tag | apply emCrossCommon.orderedEq | apply emCrossCommon.succEq
               | apply emCrossCommon.emptyEq | apply emCrossCommon.numeral | apply emCrossCommon.pairEq
               | apply emCrossCommon.both | apply emCrossCommon.either | apply emCrossCommon.iff
               | apply emCrossCommon.neg | apply emCrossCommon.some | apply emCrossCommon.every
               | apply emCrossCommon.someMem | apply emCrossCommon.allMem | apply emCrossCommon.imp)

end IU13B2.Dyadic.InternalTree.Loom
