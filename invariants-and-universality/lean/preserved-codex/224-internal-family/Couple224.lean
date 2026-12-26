import Moves224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

variable [Logic M] [Moves M] {s : F M}

omit [Logic M] in
theorem pairN {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} (a : Num A i) (b : Num A j) :
    Num A (fun x => cp (i x) (j x)) := Moves.pair a b

macro "num224" : tactic => `(tactic| repeat' first
  | with_reducible apply Moves.succ | with_reducible apply Moves.left
  | with_reducible apply Moves.right | with_reducible apply pairN
  | with_reducible assumption | (with_reducible apply start; assumption)
  | with_reducible apply fix | with_reducible apply Moves.norm
  | with_reducible apply Logic.root | with_reducible apply call)

def follows (s p q : F M) (turn : Prop) := ∀ n,
  if turn then p n = s (cp n (history p q n)) else q n = s (cp (cp n (history p q n)) (p n))

theorem twoFirst (hs : Inside s) :
    ∃ p q : F M, Inside p ∧ Inside q ∧ Inside (fun i => p (S i)) ∧
      follows s p q True ∧ follows s q (fun i => p (S i)) True := by
  let a := fun i z => s (cp i (lo z))
  let b := fun i z => s (cp i (hi z))
  let c := fun i z => cp (lo z) (cp (a i z) (b i z))
  let d := fun i z => cp (c i z) (cp (hi z) (cp (b i z) (s (cp (S i) (c i z)))))
  have hd : Step d := by intro Γ A i j h k; unfold d c a b; num224
  let w := iter (cp 0 0) d
  have hw : Inside w := iterIn _ hd
  let p := fun i => a i (w i)
  let q := fun i => b i (w i)
  have hp : Inside p := by apply Moves.graph; unfold p a; num224
  have hq : Inside q := by apply Moves.graph; unfold q b; num224
  have hr : Inside (fun i => p (S i)) := by apply Moves.graph; num224
  have l : Inside (fun i => lo (w i)) := by apply Moves.graph; num224
  have r : Inside (fun i => hi (w i)) := by apply Moves.graph; num224
  have z : w 0 = cp 0 0 := Moves.zero _ hd
  have step (i) : w (S i) = d i (w i) := Moves.next _ hd i
  have e := Moves.hist hp hq l (by rw [z,Moves.l]) (fun i => by rw [step]; unfold d; rw [Moves.l])
  have f := Moves.hist hq hr r (by rw [z,Moves.r]) (fun i => by
    unfold p a; rw [step]; unfold d; rw [Moves.r,Moves.l])
  refine ⟨p,q,hp,hq,hr,fun n => ?_,fun n => ?_⟩
  · rw [ite_true,e]
  · rw [ite_true,f]

theorem twoSecond (hs : Inside s) :
    ∃ p q r : F M, Inside p ∧ Inside q ∧ Inside r ∧
      follows s p q False ∧ follows s q r False ∧ ∀ i, p (S i) = cp (S i) (r i) := by
  let b := fun i z => s (cp (cp i (lo z)) (hi (hi z)))
  let c := fun i z => s (cp (cp i (lo (hi z))) (b i z))
  let d := fun i z => cp (cp (lo z) (cp (hi (hi z)) (b i z)))
    (cp (cp (lo (hi z)) (cp (b i z) (c i z))) (cp (S i) (c i z)))
  have hd : Step d := by intro Γ A i j h k; unfold d c b; num224
  let w := iter (cp 0 (cp 0 0)) d
  have hw : Inside w := iterIn _ hd
  let p := fun i => hi (hi (w i))
  let q := fun i => b i (w i)
  let r := fun i => c i (w i)
  have hp : Inside p := by apply Moves.graph; unfold p; num224
  have hq : Inside q := by apply Moves.graph; unfold q b; num224
  have hr : Inside r := by apply Moves.graph; unfold r c b; num224
  have l : Inside (fun i => lo (w i)) := by apply Moves.graph; num224
  have u : Inside (fun i => lo (hi (w i))) := by apply Moves.graph; num224
  have z : w 0 = cp 0 (cp 0 0) := Moves.zero _ hd
  have step (i) : w (S i) = d i (w i) := Moves.next _ hd i
  have e := Moves.hist hp hq l (by rw [z,Moves.l]) (fun i => by rw [step]; unfold d; rw [Moves.l])
  have f := Moves.hist hq hr u (by rw [z,Moves.r,Moves.l]) (fun i => by rw [step]; unfold d; rw [Moves.r,Moves.l])
  refine ⟨p,q,r,hp,hq,hr,fun n => ?_,fun n => ?_,fun n => ?_⟩
  · rw [ite_false,e]
  · rw [ite_false,f]
  · unfold p; rw [step]; unfold d; rw [Moves.r,Moves.r]

end IU224
