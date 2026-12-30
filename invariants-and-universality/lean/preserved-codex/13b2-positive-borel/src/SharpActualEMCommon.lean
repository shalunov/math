import SharpActualEMSilverTrials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- One ordinary formula for every transitive carrier. The carrier is
an argument of the semantic predicate and is never a formula parameter. -/
def emCommon (V : ZFCModel.{0}) (P : V.obj → (Nat → V.obj) → Prop) : Prop :=
  ∃ φ : Formula, ∀ U, V.isTrans U → ∀ s, (∀ n, V.mem (s n) U) →
    (sharpClassSat V.mem (fun x => V.mem x U) s φ ↔ P U s)

namespace emCommon
variable {M : ZFCModel.{0}} {P Q : M.obj → (Nat → M.obj) → Prop}

theorem atom (M : ZFCModel.{0}) (i j : Nat) :
    emCommon M (fun _ s => M.mem (s i) (s j)) := ⟨.mem i j,fun _ _ _ _ => Iff.rfl⟩
theorem equal (M : ZFCModel.{0}) (i j : Nat) :
    emCommon M (fun _ s => s i = s j) := ⟨.eq i j,fun _ _ _ _ => Iff.rfl⟩
theorem imp (hp : emCommon M P) (hq : emCommon M Q) :
    emCommon M (fun U s => P U s → Q U s) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨.imp p q,fun U tr s hs => imp_congr (hp U tr s hs) (hq U tr s hs)⟩
theorem neg (hp : emCommon M P) : emCommon M (fun U s => ¬ P U s) :=
  hp.imp (Q := fun _ _ => False) ⟨.bot,fun _ _ _ _ => Iff.rfl⟩
theorem congr (hp : emCommon M P)
    (he : ∀ U, M.isTrans U → ∀ s, (∀ n, M.mem (s n) U) → (P U s ↔ Q U s)) :
    emCommon M Q := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p,fun U tr s hs => (hp U tr s hs).trans (he U tr s hs)⟩
theorem both (hp : emCommon M P) (hq : emCommon M Q) :
    emCommon M (fun U s => P U s ∧ Q U s) := by
  apply (hp.imp hq.neg).neg.congr
  intro U _ s _
  exact ⟨fun h => ⟨Classical.byContradiction (fun n => h fun p _ => n p),
    Classical.byContradiction (fun n => h fun _ => n)⟩,fun h k => k h.1 h.2⟩
theorem either (hp : emCommon M P) (hq : emCommon M Q) :
    emCommon M (fun U s => P U s ∨ Q U s) := by
  apply (hp.neg.imp hq).congr
  intro U _ s _
  exact ⟨fun h => (Classical.em (P U s)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩
theorem iff (hp : emCommon M P) (hq : emCommon M Q) :
    emCommon M (fun U s => P U s ↔ Q U s) :=
  ((hp.imp hq).both (hq.imp hp)).congr fun _ _ _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

variable {R : M.obj → (Nat → M.obj) → M.obj → Prop}

theorem every (h : emCommon M (fun U s => R U (fun i => s (i+1)) (s 0))) :
    emCommon M (fun U s => ∀ x, M.mem x U → R U s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.all p,fun U tr s hs => forall_congr' fun x => imp_congr_right fun xu => ?_⟩
  exact hp U tr (push x s) (fun n => by cases n with | zero => exact xu | succ i => exact hs i)

theorem some (h : emCommon M (fun U s => R U (fun i => s (i+1)) (s 0))) :
    emCommon M (fun U s => ∃ x, M.mem x U ∧ R U s x) := by
  apply (every (R := fun U s x => ¬R U s x) h.neg).neg.congr
  intro _ _ _ _
  exact ⟨fun n => Classical.byContradiction fun no => n fun x xu hx => no ⟨x,xu,hx⟩,
    fun ⟨x,xu,hx⟩ n => n x xu hx⟩

theorem allMem (i : Nat) (h : emCommon M (fun U s => R U (fun j => s (j+1)) (s 0))) :
    emCommon M (fun U s => ∀ x, M.mem x (s i) → R U s x) := by
  apply (every (R := fun U s x => M.mem x (s i) → R U s x) ((atom M 0 (i+1)).imp h)).congr
  exact fun _ tr _ hs => ⟨fun k x hx => k x (tr _ (hs i) _ hx) hx,fun k x _ => k x⟩

theorem someMem (i : Nat) (h : emCommon M (fun U s => R U (fun j => s (j+1)) (s 0))) :
    emCommon M (fun U s => ∃ x, M.mem x (s i) ∧ R U s x) := by
  apply (some (R := fun U s x => M.mem x (s i) ∧ R U s x) ((atom M 0 (i+1)).both h)).congr
  exact fun _ tr _ hs => ⟨fun ⟨x,_,t⟩ => ⟨x,t⟩,fun ⟨x,hx,r⟩ => ⟨x,tr _ (hs i) _ hx,hx,r⟩⟩

theorem pairEq (M : ZFCModel.{0}) (a b c : Nat) :
    emCommon M (fun _ s => s a = M.pair (s b) (s c)) := by
  apply (every (R := fun _ s z => M.mem z (s a) ↔ z = s b ∨ z = s c)
    ((atom M 0 (a+1)).iff ((equal M 0 (b+1)).either (equal M 0 (c+1))))).congr
  intro U tr s hs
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

theorem orderedEq (M : ZFCModel.{0}) (a b c : Nat) :
    emCommon M (fun _ s => s a = M.ordered (s b) (s c)) := by
  have h : emCommon M (fun U s => ∃ u, M.mem u U ∧ ∃ v, M.mem v U ∧
      u = M.pair (s b) (s b) ∧ v = M.pair (s b) (s c) ∧ s a = M.pair u v) := by
    repeat first | apply pairEq | apply both | apply some
  apply h.congr
  intro U tr s hs
  exact ⟨fun ⟨u,_,v,_,hu,hv,e⟩ => by subst u v; exact e,fun e => by
    have hu : M.mem (M.ordered (s b) (s c)) U := e ▸ hs a
    exact ⟨_,tr _ hu _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
      _,tr _ hu _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),rfl,rfl,e⟩⟩

theorem atPair (M : ZFCModel.{0}) (a b c : Nat) :
    emCommon M (fun _ s => M.atPair (s a) (s b) (s c)) := by
  have h : emCommon M (fun _ s => ∃ z, M.mem z (s a) ∧ z = M.ordered (s b) (s c)) := by
    apply someMem
    apply orderedEq
  exact h.congr fun _ _ _ _ => ⟨fun ⟨_,hz,rfl⟩ => hz,fun ht => ⟨_,ht,rfl⟩⟩

theorem tag (M : ZFCModel.{0}) (e t i j : Nat) :
    emCommon M (fun _ s => sharpTagAt M (s e) (s t) (s i) (s j)) := by
  have h : emCommon M (fun U s => ∃ x, M.mem x U ∧
      M.atPair (s e) (s t) x ∧ M.atPair x (s i) (s j)) := by
    repeat first | apply atPair | apply both | apply some
  exact h.congr fun _ tr _ hs => ⟨fun ⟨x,_,r⟩ => ⟨x,r⟩,fun ⟨x,a,b⟩ =>
    ⟨x,(emGD.parts tr (tr _ (hs e) _ a)).2,a,b⟩⟩

theorem emptyEq (M : ZFCModel.{0}) (a : Nat) :
    emCommon M (fun _ s => s a = M.empty) := by
  apply (every (R := fun _ s z => ¬ M.mem z (s a)) (atom M 0 (a+1)).neg).congr
  intro _ tr _ hs
  constructor
  · intro h
    exact M.laws.ext _ _ fun z => iff_of_false (fun hz => h _ (tr _ (hs a) _ hz) hz)
      (M.laws.empty_spec z)
  · intro eq z _ hz
    exact M.laws.empty_spec _ (eq ▸ hz)

theorem succEq (M : ZFCModel.{0}) (a b : Nat) :
    emCommon M (fun _ s => s a = M.succ (s b)) := by
  apply (every (R := fun _ s z => M.mem z (s a) ↔ M.mem z (s b) ∨ z = s b)
    ((atom M 0 (a+1)).iff ((atom M 0 (b+1)).either (equal M 0 (b+1))))).congr
  intro U tr s hs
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

theorem numeral (M : ZFCModel.{0}) (n a : Nat) :
    emCommon M (fun _ s => s a = sharpTag M n) := by
  induction n generalizing a with
  | zero => exact emptyEq M a
  | succ n ih =>
    have h : emCommon M (fun U s => ∃ x, M.mem x U ∧ x = sharpTag M n ∧ s a = M.succ x) := by
      apply some
      exact (ih 0).both (succEq M (a+1) 0)
    apply h.congr
    intro _ tr _ hs
    constructor
    · rintro ⟨_,_,rfl,e⟩
      exact e
    · intro e
      have hu : M.mem (M.succ (sharpTag M n)) _ := e ▸ hs a
      exact ⟨_,tr _ hu _ ((M.mem_succ _ _).mpr (.inr rfl)),rfl,e⟩

end emCommon

macro "emCommonD" : tactic => `(tactic|
  repeat first | apply emCommon.atom | apply emCommon.equal | apply emCommon.atPair
               | apply emCommon.tag | apply emCommon.orderedEq | apply emCommon.succEq
               | apply emCommon.emptyEq | apply emCommon.numeral | apply emCommon.pairEq
               | apply emCommon.both | apply emCommon.either | apply emCommon.iff
               | apply emCommon.neg | apply emCommon.some | apply emCommon.every
               | apply emCommon.someMem | apply emCommon.allMem | apply emCommon.imp)

end IU13B2.Dyadic.InternalTree.Loom
