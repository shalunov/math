import SharpActualEMMountedPadded
import SharpActualEMHullClosure

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {U : M.obj}

/-- A plain formula with all quantifiers interpreted in U. Local
combinators adapted from Separation16410 keep the transitivity
requirements explicit for the bounded quantifiers. -/
def emGD (M : ZFCModel.{0}) (U : M.obj) (P : (Nat → M.obj) → Prop) : Prop :=
  ∃ p : Formula, ∀ s, (∀ n, M.mem (s n) U) →
    (sharpClassSat M.mem (fun x => M.mem x U) s p ↔ P s)

namespace emGD
variable {P Q : (Nat → M.obj) → Prop}
theorem atom (M : ZFCModel.{0}) (U : M.obj) (i j : Nat) :
    emGD M U (fun s => M.mem (s i) (s j)) := ⟨.mem i j, fun _ _ => Iff.rfl⟩
theorem equal (M : ZFCModel.{0}) (U : M.obj) (i j : Nat) :
    emGD M U (fun s => s i = s j) := ⟨.eq i j, fun _ _ => Iff.rfl⟩
theorem imp (hp : emGD M U P) (hq : emGD M U Q) : emGD M U (fun s => P s → Q s) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨.imp p q, fun s _h => imp_congr (hp s _h) (hq s _h)⟩
theorem neg (hp : emGD M U P) : emGD M U (fun s => ¬ P s) :=
  hp.imp (Q := fun _ => False) ⟨.bot, fun _ _ => Iff.rfl⟩
theorem congr (hp : emGD M U P) (he : ∀ s, (∀ n, M.mem (s n) U) → (P s ↔ Q s)) : emGD M U Q := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p, fun s h => (hp s h).trans (he s h)⟩
theorem both (hp : emGD M U P) (hq : emGD M U Q) : emGD M U (fun s => P s ∧ Q s) := by
  apply (hp.imp hq.neg).neg.congr
  intro s _
  exact ⟨fun h => ⟨Classical.byContradiction (fun n => h fun p _ => n p),
    Classical.byContradiction (fun n => h fun _ => n)⟩, fun h k => k h.1 h.2⟩
theorem either (hp : emGD M U P) (hq : emGD M U Q) : emGD M U (fun s => P s ∨ Q s) := by
  apply (hp.neg.imp hq).congr
  intro s _
  exact ⟨fun h => (Classical.em (P s)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩
theorem iff (hp : emGD M U P) (hq : emGD M U Q) : emGD M U (fun s => P s ↔ Q s) :=
  ((hp.imp hq).both (hq.imp hp)).congr fun _ _ => ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩

theorem every {R : (Nat → M.obj) → M.obj → Prop}
    (h : emGD M U (fun s => R (fun i => s (i+1)) (s 0))) :
    emGD M U (fun s => ∀ x, M.mem x U → R s x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.all p,fun s hs => forall_congr' fun x => imp_congr_right fun xu => ?_⟩
  exact hp (push x s) (fun n => by cases n with | zero => exact xu | succ i => exact hs i)

theorem some {R : (Nat → M.obj) → M.obj → Prop}
    (h : emGD M U (fun s => R (fun i => s (i+1)) (s 0))) :
    emGD M U (fun s => ∃ x, M.mem x U ∧ R s x) := by
  apply (every (R := fun s x => ¬R s x) h.neg).neg.congr
  intro s _
  exact ⟨fun n => Classical.byContradiction fun no => n fun x xu hx => no ⟨x,xu,hx⟩,
    fun ⟨x,xu,hx⟩ n => n x xu hx⟩

theorem allMem (tr : M.isTrans U) (i : Nat) {R : (Nat → M.obj) → M.obj → Prop}
    (h : emGD M U (fun s => R (fun j => s (j+1)) (s 0))) :
    emGD M U (fun s => ∀ x, M.mem x (s i) → R s x) := by
  apply (every (R := fun s x => M.mem x (s i) → R s x) ((atom M U 0 (i+1)).imp h)).congr
  exact fun s hs => ⟨fun k x hx => k x (tr _ (hs i) _ hx) hx,fun k x _ => k x⟩

theorem someMem (tr : M.isTrans U) (i : Nat) {R : (Nat → M.obj) → M.obj → Prop}
    (h : emGD M U (fun s => R (fun j => s (j+1)) (s 0))) :
    emGD M U (fun s => ∃ x, M.mem x (s i) ∧ R s x) := by
  apply (some (R := fun s x => M.mem x (s i) ∧ R s x) ((atom M U 0 (i+1)).both h)).congr
  exact fun s hs => ⟨fun ⟨x,_,t⟩ => ⟨x,t⟩,fun ⟨x,hx,r⟩ => ⟨x,tr _ (hs i) _ hx,hx,r⟩⟩

theorem pairEq (tr : M.isTrans U) (a b c : Nat) :
    emGD M U (fun s => s a = M.pair (s b) (s c)) := by
  apply (every (M := M) (U := U) (R := fun s z => M.mem z (s a) ↔ z = s b ∨ z = s c)
    ((atom M U 0 (a+1)).iff ((equal M U 0 (b+1)).either (equal M U 0 (c+1))))).congr
  intro s hs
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

theorem orderedEq (tr : M.isTrans U) (a b c : Nat) :
    emGD M U (fun s => s a = M.ordered (s b) (s c)) := by
  have h : emGD M U (fun s => ∃ u, M.mem u U ∧ ∃ v, M.mem v U ∧
      u = M.pair (s b) (s b) ∧ v = M.pair (s b) (s c) ∧ s a = M.pair u v) := by
    repeat first | apply pairEq tr | apply both | apply some
  apply h.congr
  intro s hs
  exact ⟨fun ⟨u,_,v,_,hu,hv,e⟩ => by subst u v; exact e,fun e => by
    have h : M.mem (M.ordered (s b) (s c)) U := e ▸ hs a
    exact ⟨_,tr _ h _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
      _,tr _ h _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),rfl,rfl,e⟩⟩

theorem atPair (tr : M.isTrans U) (a b c : Nat) :
    emGD M U (fun s => M.atPair (s a) (s b) (s c)) := by
  have h : emGD M U (fun s => ∃ z, M.mem z (s a) ∧ z = M.ordered (s b) (s c)) := by
    apply someMem tr
    apply orderedEq tr
  exact h.congr fun _ _ => ⟨fun ⟨_,hz,rfl⟩ => hz,fun ht => ⟨_,ht,rfl⟩⟩

theorem parts (tr : M.isTrans U) {x y : M.obj} (p : M.mem (M.ordered x y) U) :
    M.mem x U ∧ M.mem y U := by
  have h := tr _ p _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨tr _ h _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ h _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem tag (tr : M.isTrans U) (e t i j : Nat) :
    emGD M U (fun s => sharpTagAt M (s e) (s t) (s i) (s j)) := by
  have h : emGD M U (fun s => ∃ x, M.mem x U ∧
      M.atPair (s e) (s t) x ∧ M.atPair x (s i) (s j)) := by
    repeat first | apply atPair tr | apply both | apply some
  exact h.congr fun _ hs => ⟨fun ⟨x,_,r⟩ => ⟨x,r⟩,fun ⟨x,a,b⟩ =>
    ⟨x,(parts tr (tr _ (hs e) _ a)).2,a,b⟩⟩

end emGD
end IU13B2.Dyadic.InternalTree.Loom
