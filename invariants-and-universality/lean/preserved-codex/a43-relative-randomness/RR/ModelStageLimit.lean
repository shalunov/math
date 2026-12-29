import RR.ModelFamilyError
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

open Trial
variable {G : Real M → Prop}

theorem discardedC (u : ChoiceDef M P) : Region M (fun x => ¬ discarded P x) :=
  fun x => (discardedR u x).neg

theorem left_shrinks (u : ChoiceDef M P) (l : nested P) (a : Moves M)
    (n : N M) (t : i ≤ j) (x : Real M) : err a (left P i) n x ≤ err a (left P j) n x :=
  err_mono a (leftR u _) (leftR u _) (fun y v h => v (l t y h)) n x

theorem limiting (a : Moves M) (u : ChoiceDef M P) (l : nested P) (n : N M) :
    ∀ x, ∃ i, err a (fun x => ¬discarded P x) n x ≤ err a (left P i) n x := by
  let G := fun x => ¬discarded P x
  have q : Region M G := discardedC u
  apply D.ind (r:=fun n => ∀ x, ∃ i, err a G n x ≤ err a (left P i) n x) _ _ _ n
  · apply allR
    apply D.exN
    let j := (Num.norm (V.root M)).up.up
    let y := (RV.view (V.last (base M))).up
    exact (errD a q j y).le (familyErr a u (Num.norm (V.last _)) j y)
  · intro x
    by_cases h : G x
    · exact ⟨0,by rw [err_good a q _ h];exact zle _⟩
    obtain ⟨i,t⟩ := not_not.mp h
    refine ⟨i,?_⟩
    rw [err0 a q,err0 a (leftR u i),seed,seed,ite_eq_right h,
      ite_eq_right (show ¬left P i x from fun r => r t)]
    exact refl _
  intro j ih x
  by_cases h : G x
  · exact ⟨0,by rw [err_good a q _ h];exact zle _⟩
  obtain ⟨i,t⟩ := not_not.mp h
  let R := fun s k => err a G j (a.T s x) ≤ err a (left P k) j (a.T s x)
  have d : SeqDef M R := by
    intro Γ A I J p r
    let y := a.stepD p (RV.const x)
    exact (errD a q (Num.const _) y).le (familyErr a u r (Num.const _) y)
  obtain ⟨w,e⟩ := Consumer.finite_witness d (eight a.m) (fun s _ => ih (a.T s x))
  obtain ⟨k,b⟩ := finite_bound (look_in w) (eight a.m)
  refine ⟨plus i k,?_⟩
  have z : ¬left P (plus i k) x := fun r => r (l (leP _ _) _ t)
  rw [errS a q,errS a (leftR u _),flow,flow,ite_eq_right h,ite_eq_right z]
  exact sigma_mono (err_inside a q j x) (err_inside a (leftR u _) j x)
    (fun s v => ll (e _ v) (left_shrinks u l a j (ll (b s v) (leQ _ _)) _))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
