import Directed.PauseFirst
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def shellStep (f : Fn M) (b i w : N M) :=
  cp w (cp b (fence f (cp (cp i w) b)))

def shell (f : Fn M) (b : N M) := iter 0 (shellStep f b)

theorem shellD (h : Inside f) (b : Num A p) (i : Num A q) (w : Num A r) :
    Num A (fun z => shellStep f (p z) (q z) (r z)) :=
  w.cp (b.cp (fenceD h ((i.cp w).cp b)))

theorem shellAtD (h : Inside f) (b : Num A p) (i : Num A q) :
    Num A (fun z => shell f (p z) (q z)) :=
  Num.iter (s:=fun z => shellStep f (p z)) (Num.const 0) i
    (shellD h b.up.up (Num.norm (V.last _)).up (Num.norm (V.last _)))

theorem shell_steps (h : Inside f) (b : N M) : Step (shellStep f b) :=
  fun i w => shellD h (Num.const _) i w

theorem left_le (n m : N M) : n ≤ cp n m := by
  simpa only [lo_cp] using lo_le (cp n m)

theorem right_le (n m : N M) : m ≤ cp n m := by
  simpa only [hi_cp] using Product.hi_le (cp n m)

theorem shell_mono (h : Inside f) (b : N M) (l : i ≤ j) : shell f b i ≤ shell f b j := by
  apply advance_le (f:=shell f b)
    (graph_exists (shellAtD h (Num.const _) (Num.norm (V.root M)))) _ l
  intro n
  rw [shell,iter_succ _ (shell_steps h b)]
  exact left_le _ _

theorem shell_history (h : Inside f) (u : Inside a) (v : Inside b) (r : PlaysII f a b)
    (g : ∀ j, j < i → a j ≤ k) : history a b i ≤ shell f k i := by
  revert g
  apply D.ind (r:=fun i => (∀ j, j < i → a j ≤ k) → history a b i ≤ shell f k i) _ _ _ i
  · let i := Num.norm (V.root M)
    apply D.imp _ ((Num.history (FnV.fixed u) (FnV.fixed v) i).le (shellAtD h (Num.const _) i))
    apply D.allN
    let j := Num.norm (V.last (base M))
    exact (j.lt i.up).imp (((FnV.fixed u).call j).le (Num.const _))
  · intro _
    rw [hist_zero u v,shell,iter_zero _ (shell_steps h k)]
    exact refl _
  intro n t p
  have e := t (fun j z => p j (IU823FO.trans z (next _)))
  have l := p n (next _)
  rw [hist_s u v,shell,iter_succ _ (shell_steps h k),r n]
  exact cpMono e (cpMono l (guarded h (cpMono (cpMono (refl n) e) l)))

theorem shell_stakes (h : Inside f) (u : Inside a) (v : Inside b) (r : PlaysII f a b)
    (g : ∀ j, j ≤ i → a j ≤ k) (e : i ≤ n) : stakes b i ≤ shell f k (S n) := by
  have y := shell_history (i:=S i) h u v r (fun j z => g j (ltS.mp z))
  rw [hist_s u v] at y
  exact ll (lo_le _) (ll (right_le _ _) (ll (right_le _ _)
    (ll y (shell_mono h k (Sle.mpr (llt e (next _)))))))

end Game

end Observation

end Directed
