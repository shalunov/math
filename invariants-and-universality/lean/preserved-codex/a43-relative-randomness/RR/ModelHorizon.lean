import RR.ModelLawIteration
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

namespace Trial
variable (c : Coins m)
variable {p q z : Op M}

def depthStep (_ l : N M) := cp (S (eight m)) (plus c.width l)
def depth (n : N M) := iter 0 (depthStep c) n
theorem depthPC (u : Computes (Null M) a) :
    Computes (Null M) (fun i => depth c (a i)) :=
  loop (s:=fun _ => depthStep c) u (kon _) ((kon _).pair ((kon _).add ident.right.right))

theorem depthD {I : Γ → N M} (i : Num A I) : Num A (fun z => depth c (I z)) :=
  (FnV.fixed (depthPC c ident).1).call i

theorem depthS (n : N M) : depth c (S n) = cp (S (eight m)) (plus c.width (depth c n)) :=
  iter_succ _ (s:=depthStep c) (fun _ j => (Num.const _).cp ((Num.const _).add j)) _

theorem draw_agree (n : N M) (u : Agree x y (depth c (S n))) : c.draw x = c.draw y := by
  rw [depthS] at u
  have h : Agree (lane 0 x) (lane 0 y) c.width := by
    intro j t
    rw [lane_bit,lane_bit]
    exact u _ (cp_lt (llt (monoL _ (zle _)) (strictR _ (tll t (leP _ _)))))
  unfold Coins.draw
  rw [cyl_eq h]

theorem lanes_agree (n : N M) (u : Agree x y (depth c (S n))) (i : N M) (t : i < eight m) :
    Agree (lane (S i) x) (lane (S i) y) (depth c n) := by
  rw [depthS] at u
  intro j l
  rw [lane_bit,lane_bit]
  exact u _ (cp_lt (llt (monoL _ (monoS (le_of_lt t))) (strictR _ (tll l (leQ _ _)))))

theorem fixed_width (sol : Solves c p q z) (x : Real M) (n w : N M)
    (y r : Real M) (h : Agree y r (depth c n)) : trial z x n w y = trial z x n w r := by
  apply D.ind (r:=fun n => ∀ w y r, Agree y r (depth c n) →
    trial z x n w y = trial z x n w r) _ _ _ n w y r h
  · apply D.allN;apply allR;apply allR
    let i := (Num.norm (V.root M)).up.up.up
    let j := (Num.norm (V.last (base M))).up.up
    let u := (RV.view (V.last (base M).up)).up
    let v := RV.view (V.last (base M).up.up)
    exact (agreeD u v (depthD c i)).imp (Path.eqD (trialD z (RV.const _) i j u)
      (trialD z (RV.const _) i j v))
  · intro w y r _
    rw [sol.1,sol.1]
  intro n ih w y r a
  rw [sol.2,foldRows,foldRows,draw_agree c n a]
  apply threshold_eq (fun i => applyD q i (branchD z x n w i (laneD i.s (RV.const y))))
    (fun i => applyD q i (branchD z x n w i (laneD i.s (RV.const r))))
  intro i t
  rw [ih _ _ _ (lanes_agree c n a i t)]

end Trial

end Shift
end Lottery
end Listing
end RR.Internal
