import IU13BCandidateMatrix

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

/-! A closure calculus for first-order tests of the natural-number
diagram. Every rule carries both a defining formula (for uniform
selection of a sequence) and its Borel interpretation. -/
abbrev Pred (M : ZFCModel.{0}) :=
  M.obj → M.obj → M.obj → M.obj → (Nat → M.obj) → Prop

structure Arith (M : ZFCModel.{0}) (P : Pred M) : Prop where
  formula : ∀ (o h r w : Nat) (a : Nat → Nat),
    M.D (fun s => P (s o) (s h) (s r) (s w) (s ∘ a))
  event : ∀ {T C h}, (∀ X, M.mem X T ↔ CantorOpen M X) →
    Generated M (M.power M.omega) T C → Pairing M h →
    ∀ (w : M.obj) (a : Nat → M.obj), (∀ i, M.mem (a i) M.omega) →
      Event M C (fun r => P M.omega h r w a)

namespace Arith
variable (N : ZFCModel.{0}) {P Q : Pred M}

theorem equal (i j : Nat) : Arith N (fun _ _ _ _ a => a i = a j) :=
  ⟨fun _ _ _ _ a => D.equal _ (a i) (a j),fun _ c _ _ _ _ => constant c.sigma _⟩

theorem mem (i j : Nat) : Arith N (fun _ _ _ _ a => N.mem (a i) (a j)) :=
  ⟨fun _ _ _ _ a => D.atom _ (a i) (a j),fun _ c _ _ _ _ => constant c.sigma _⟩

theorem param (i : Nat) : Arith N (fun _ _ _ w a => N.mem (a i) w) :=
  ⟨fun _ _ _ w a => D.atom _ (a i) w,fun _ c _ _ _ _ => constant c.sigma _⟩

theorem bit (t i j : Nat) : Arith N (fun _ h r _ a => Bit N h (a t) r (a i) (a j)) :=
  ⟨fun _ h r _ a => dBit _ h (a t) r (a i) (a j),
    fun top c p _ _ e => digit top c p (e t) (e i) (e j)⟩

theorem conj (a : Arith M P) (b : Arith M Q) :
    Arith M (fun o h r w s => P o h r w s ∧ Q o h r w s) :=
  ⟨fun o h r w s => (a.formula o h r w s).both (b.formula o h r w s),
    fun t c p w s m => (a.event t c p w s m).both (b.event t c p w s m) c.sigma⟩

theorem iff (a : Arith M P) (b : Arith M Q) :
    Arith M (fun o h r w s => P o h r w s ↔ Q o h r w s) :=
  ⟨fun o h r w s => (a.formula o h r w s).iff (b.formula o h r w s),
    fun t c p w s m => (a.event t c p w s m).iff (b.event t c p w s m) c.sigma⟩

theorem imp (a : Arith M P) (b : Arith M Q) :
    Arith M (fun o h r w s => P o h r w s → Q o h r w s) :=
  ⟨fun o h r w s => (a.formula o h r w s).imp (b.formula o h r w s),
    fun t c p w s m => (a.event t c p w s m).imp (b.event t c p w s m) c.sigma⟩

theorem family (a : Arith M P) (h w : M.obj) (s : Nat → M.obj) :
    Family M (fun i r => P M.omega h r w (push i s)) := by
  let env := push M.omega (push h (push w s))
  let v := push 0 (fun j => j+5)
  obtain ⟨R,q⟩ := M.relate M.omega (M.power M.omega) env
    (fun x => P (x 2) (x 3) (x 1) (x 4) (x ∘ v)) (by
      apply (a.formula 5 6 1 7 (push 0 (fun i => i+8))).congr
      intro u
      have eq : u ∘ push 0 (fun i => i+8) = push (u 0) (push (u 1) (fun i => u (i+5))) ∘ v := by
        funext j
        cases j <;> rfl
      rw [eq]
      exact Iff.rfl)
  refine ⟨R,q.1,?_⟩
  intro i r hi hr
  refine (q.2 _ _ hi hr).trans ?_
  change P M.omega h r w (push i (push r env) ∘ v) ↔ _
  have eq : push i (push r env) ∘ v = push i s := by
    funext j
    cases j <;> rfl
  rw [eq]

theorem next (a : Arith M P) (o h r w : Nat) (s : Nat → Nat) :
    M.D (fun u => P (u (o+1)) (u (h+1)) (u (r+1)) (u (w+1))
      (push (u 0) ((fun i => u (i+1)) ∘ s))) := by
  apply (a.formula (o+1) (h+1) (r+1) (w+1) (push 0 (fun i => s i + 1))).congr
  intro u
  have eq : u ∘ push 0 (fun i => s i + 1) = push (u 0) ((fun i => u (i+1)) ∘ s) := by
    funext j
    cases j <;> rfl
  rw [eq]

theorem all (a : Arith M P) :
    Arith M (fun o h r w s => ∀ i, M.mem i o → P o h r w (push i s)) := by
  constructor
  · intro o h r w s
    apply D.every
    exact (D.atom M 0 (o+1)).imp (a.next o h r w s)
  intro _ _ h t c p w s m
  exact every_event c.sigma (a.family h w s) fun i hi =>
    a.event t c p w (push i s) (by rintro (_|j); exact hi; exact m j)

theorem some (a : Arith M P) :
    Arith M (fun o h r w s => ∃ i, M.mem i o ∧ P o h r w (push i s)) := by
  constructor
  · intro o h r w s
    apply D.some
    exact (D.atom M 0 (o+1)).both (a.next o h r w s)
  intro _ _ h t c p w s m
  exact exists_event c.sigma (a.family h w s) fun i hi =>
    a.event t c p w (push i s) (by rintro (_|j); exact hi; exact m j)

end Arith

end IU13B.ModelBT.Wadge.Projective.Candidate
