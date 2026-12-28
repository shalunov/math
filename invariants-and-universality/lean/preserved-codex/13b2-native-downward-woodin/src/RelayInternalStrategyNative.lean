import RelayInternalPrefixesNative
set_option autoImplicit false
set_option warningAsError true

open IU16410
namespace IU13B2.Dyadic.InternalTree.Loom

private def liftIndices (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

private def renameFormula (r : Nat → Nat) : Formula → Formula
  | .eq i j => .eq (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .bot => .bot
  | .imp p q => .imp (renameFormula r p) (renameFormula r q)
  | .all p => .all (renameFormula (liftIndices r) p)

private theorem rename_holds {D : Type} (mem : D → D → Prop) (f : Formula)
    (r : Nat → Nat) (s : Nat → D) :
    (renameFormula r f).holds mem s ↔ f.holds mem (fun n => s (r n)) := by
  induction f generalizing r s with
  | eq i j => rfl
  | mem i j => rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp r s) (hq r s)
  | all p hp =>
    unfold renameFormula Formula.holds
    apply forall_congr'
    intro x
    rw [hp]
    have same : (fun n => push x s (liftIndices r n)) =
        push x (fun n => s (r n)) := by
      funext n
      cases n <;> rfl
    rw [same]

private def neg (p : Formula) := Formula.imp p Formula.bot
private def both (p q : Formula) := neg (.imp p (neg q))
private def iffForm (p q : Formula) := both (.imp p q) (.imp q p)
private def some (p : Formula) := neg (.all (neg p))

private theorem both_holds {D : Type} (m : D → D → Prop) (s : Nat → D)
    (p q : Formula) : (both p q).holds m s ↔ p.holds m s ∧ q.holds m s := by
  classical
  simp [both, neg, Formula.holds]

private theorem some_holds {D : Type} (m : D → D → Prop) (s : Nat → D)
    (p : Formula) : (some p).holds m s ↔ ∃ a, p.holds m (push a s) := by
  classical
  simp [some, neg, Formula.holds]

private def prefixAt (a n x : Nat) : Formula :=
  .all (iffForm (.mem 0 (a+1)) (both (.mem 0 (n+1)) (.mem 0 (x+1))))

private theorem prefix_holds {V : ZFCModel.{0}} (s : Nat → V.obj) (a n x : Nat) :
    (prefixAt a n x).holds V.mem s ↔ InternalPrefix V (s n) (s x) (s a) := by
  unfold prefixAt Formula.holds InternalPrefix
  apply forall_congr'
  intro j
  rw [iffForm, both_holds]
  simp only [Formula.holds, push, both_holds]
  exact ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.mp,e.mpr⟩⟩

private def insertOpponent : Nat → Nat
  | 0 => 0
  | 1 => 1
  | i+2 => i+3

private def leadBit (q : Formula) : Formula :=
  some (both (prefixAt 0 1 2) (renameFormula insertOpponent q))

private theorem leadBit_holds {V : ZFCModel.{0}} (q : Formula) (p : Nat → V.obj)
    (n x : V.obj) :
    (leadBit q).holds V.mem (push n (push x p)) ↔
      ∃ a, InternalPrefix V n x a ∧ q.holds V.mem (push a (push n p)) := by
  unfold leadBit
  rw [some_holds]
  apply exists_congr
  intro a
  rw [both_holds,prefix_holds,rename_holds]
  have same : (fun i => push a (push n (push x p)) (insertOpponent i)) =
      push a (push n p) := by
    funext i
    rcases i with _|(_|i) <;> rfl
  rw [same]
  rfl

/-- The actual response bit set is obtained by one instance of internal separation,
uniformly at all internal finite histories. The input formula only sees the internal
length, the opponent's true prefix, and fixed game parameters. -/
theorem internal_lead_response (V : ZFCModel.{0}) (q : Formula) (p : Nat → V.obj) (x : V.obj) :
    ∃ b, V.mem b (V.power V.omega) ∧ ∀ n, V.mem n V.omega →
      ∀ a, InternalPrefix V n x a →
        (V.mem n b ↔ q.holds V.mem (push a (push n p))) := by
  obtain ⟨b,h⟩ := V.laws.separation (leadBit q) (push x p) V.omega
  refine ⟨b,(V.laws.power_spec _ _).mpr (fun n t => ((h _).mp t).1),?_⟩
  intro n hn a pr
  rw [h, and_iff_right hn, leadBit_holds]
  obtain ⟨u,hu,only⟩ := InternalPrefix.exists_unique V n x
  exact ⟨fun ⟨v,pv,t⟩ => ((only v pv).trans (only a pr).symm) ▸ t, fun t => ⟨a,pr,t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
