import FirstJump.Internal.Estimates.Normalize

/-! The selector is fixed on (r,u). F and G are counts after the integration
over the random history and the fresh sample. The unsigned envelope enters
only in comparing these counts. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open Dyad
variable {R U p : N M} {cr : Coins R} {cu : Coins U} {q : Selector M}
    {F G H : N M → N M → N M} {D : Real M → Prop} {v : Real M → N M}

def select (cr : Coins R) (cu : Coins U) (q : Selector M)
    (F : N M → N M → N M) (i j : N M) :=
  if q.Hit (point cr i) (point cu j) then F i j else 0

def env (cr : Coins R) (D : Real M → Prop) (v : Real M → N M)
    (H : N M → N M → N M) (i j : N M) :=
  if D (point cr i) then H (v (point cr i)) j else 0

def sample (cr : Coins R) (cu : Coins U) (p : N M) (q : Selector M)
    (F : N M → N M → N M) : Dyad M :=
  ⟨stretch (norm₁ R U (select cr cu q F)) q.k,denom cr cu p⟩

theorem env_price (cr : Coins R) (cu : Coins U) (p : N M) (q : Selector M) :
    sample cr cu p q (env cr D v H) = ⟨average cr cu D v q H,denom cr cu p⟩ := by
  unfold sample average
  apply congrArg (fun n => Dyad.mk (stretch n q.k) _)
  apply congrArg (sigma U)
  funext j
  apply congrArg (sigma R)
  funext i
  unfold select env retain
  by_cases a : D (point cr i) <;> by_cases b : q.Hit (point cr i) (point cu j) <;>
    simp [a,b]

theorem Matrix.select' (h : Matrix F) (cr : Coins R) (cu : Coins U) (q : Selector M) :
    Matrix (select cr cu q F) := fun i j =>
  Num.cond (q.hitD (pointD cr i) (pointD cu j)) (h i j) (Num.const _)

theorem Matrix.env' (h : Matrix H) (cr : Coins R) (d : Region M D) (w : Measured v) :
    Matrix (env cr D v H) := fun i j =>
  Num.cond (d (pointD cr i)) (h (w (pointD cr i)) j) (Num.const _)

theorem norm₁_le (h : Matrix F) (g : Matrix G)
    (l : ∀ i j, i < R → j < U → F i j ≤ G i j) : norm₁ R U F ≤ norm₁ R U G := by
  apply sigma_mono (Matrix.total h.flip _) (Matrix.total g.flip _)
  exact fun j v => sigma_mono (Matrix.row (f:=fun i j => F j i) h.flip j) (Matrix.row (f:=fun i j => G j i) g.flip j) (fun i t => l i j t v)

theorem norm₁_add (h : Matrix F) (g : Matrix G) (R U : N M) :
    norm₁ R U (fun i j => plus (F i j) (G i j)) = plus (norm₁ R U F) (norm₁ R U G) := by
  unfold norm₁
  rw [←sigma_add (Matrix.total h.flip R) (Matrix.total g.flip R)]
  exact congrArg (sigma U) (funext fun j => sigma_add (Matrix.row (f:=fun i j => F j i) h.flip j) (Matrix.row (f:=fun i j => G j i) g.flip j) R)

theorem sample_le (h : Matrix F) (g : Matrix G)
    (l : ∀ i j, i < R → j < U → F i j ≤ G i j) :
    sample cr cu p q F ≤ sample cr cu p q G := by
  apply same.mpr
  apply stretch_mono
  apply norm₁_le (h.select' _ _ _) (g.select' _ _ _)
  intro i j v w
  unfold select
  by_cases a : q.Hit (point cr i) (point cu j)
  · rw [ite_eq_left a,ite_eq_left a]
    exact l _ _ v w
  rw [ite_eq_right a,ite_eq_right a]
  exact refl _

theorem sample_add (h : Matrix F) (g : Matrix G) :
    sample cr cu p q (fun i j => plus (F i j) (G i j)) ≤
      sample cr cu p q F + sample cr cu p q G := by
  apply ((own (sample cr cu p q (fun i j => plus (F i j) (G i j)))).le
    ((own (sample cr cu p q F)).add (own (sample cr cu p q G)))).mpr
  change stretch (norm₁ R U _) _ ≤ plus (stretch (norm₁ R U _) _) (stretch (norm₁ R U _) _)
  rw [←stretch_add,←norm₁_add (h.select' cr cu q) (g.select' cr cu q)]
  have e : select cr cu q (fun i j => plus (F i j) (G i j)) =
      fun i j => plus (select cr cu q F i j) (select cr cu q G i j) := by
    funext i j
    by_cases a : q.Hit (point cr i) (point cu j) <;> simp [select,a,p0]
  rw [e]
  exact refl _

theorem sample_drift (h : Matrix F) (g : Matrix G) (w : Matrix H)
    (l : ∀ i j, i < R → j < U → F i j ≤ plus (G i j) (H i j)) :
    sample cr cu p q F ≤ sample cr cu p q G + sample cr cu p q H :=
  le_le (sample_le h (fun i j => (g i j).add (w i j)) l) (sample_add g w)

end FirstJump.Internal.Estimates
