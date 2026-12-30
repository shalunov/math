import FirstJump.Internal.Estimates.Sum

/-! Integrating a fiber cardinal bound against every internal nonnegative
integer weight. -/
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

def countAt (n : N M) (P : N M → Prop) (f : Fn M) (j : N M) :=
  sigma n (fun i => if P i ∧ f i = j then 1 else 0)

def weighted (n : N M) (P : N M → Prop) (f g : Fn M) :=
  sigma n (fun i => if P i then g (f i) else 0)

variable {P : N M → Prop} {f g : Fn M} {n m t b : N M}

theorem fiber_in (p : LocalPred M P) (a : Inside f) (n : N M) :
    Inside (countAt n P f) := by
  apply graph_exists
  let i := Num.norm (V.last (base M))
  exact sigmaD (F:=fun z j => if P j ∧ f j = asN M z then 1 else 0)
    (Num.const _) (Num.cond ((p i).and (((FnV.fixed a).call i).eq
      (Num.norm (V.root M)).up)) (Num.const _) (Num.const _))

theorem fibers (p : LocalPred M P) (a : Inside f) (w : Inside g)
    (range : ∀ i, i < n → P i → f i < m) :
    weighted n P f g = sigma m (fun j => times (countAt n P f j) (g j)) := by
  let F (i j : N M) := if P i ∧ f i = j then g j else 0
  have h : Matrix F := fun i j => Num.cond
    ((p i).and (((FnV.fixed a).call i).eq j)) ((FnV.fixed w).call j) (Num.const _)
  have d : Inside (fun i => if P i then g (f i) else 0) := by
    let i := Num.norm (V.root M)
    exact graph_exists (Num.cond (p i) ((FnV.fixed w).call ((FnV.fixed a).call i)) (Num.const _))
  have left : weighted n P f g = sigma n (fun i => sigma m (F i)) := by
    apply sigma_eq d (h.total m)
    intro i l
    by_cases e : P i
    · rw [ite_eq_left e]
      have v : F i = fun j => if f i = j then g (f i) else 0 := by
        funext j
        by_cases q : f i = j
        · simp [F,e,q]
        simp [F,e,q]
      rw [v,singleton_sum _ _ _ (range i l e)]
    have v : F i = fun _ => 0 := by funext j; simp [F,e]
    rw [ite_eq_right e,v]
    exact (times_zero _).symm
  rw [left,interchange h]
  apply congrArg (sigma m)
  funext j
  let R := fun i => P i ∧ f i = j
  have d' : LocalPred M R := fun t => (p t).and (((FnV.fixed a).call t).eq (Num.const _))
  have eq (v : N M) : (fun i => if P i ∧ f i = j then v else 0) =
      (fun i => @ite _ (R i) (Classical.propDecidable _) v 0) := by
    funext i
    by_cases e : P i ∧ f i = j
    · rw [ite_eq_left e, ite_eq_left (show R i from e)]
    rw [ite_eq_right e, ite_eq_right (show ¬ R i from e)]
  change (sigma n fun i => if P i ∧ f i = j then g j else 0) = _
  unfold countAt
  rw [eq (g j),eq 1]
  exact sigma_weight R d' n (g j)

theorem weighted_bound (p : LocalPred M P) (a : Inside f) (w : Inside g)
    (range : ∀ i, i < n → P i → f i < m)
    (law : ∀ j, j < m → stretch (countAt n P f j) t ≤ b) :
    stretch (weighted n P f g) t ≤ times b (sigma m g) := by
  let i := Num.norm (V.root M)
  let x := (FnV.fixed (fiber_in p a n)).call i
  let y := (FnV.fixed w).call i
  have hd : Inside (fun j => times (countAt n P f j) (g j)) := graph_exists (timesD x y)
  rw [fibers p a w range,←sigma_stretch hd,←sigma_times b w]
  have ht : Inside (fun j => stretch (times (countAt n P f j) (g j)) t) :=
    graph_exists (stretchD (timesD x y) (Num.const t))
  have hb : Inside (fun j => times b (g j)) := graph_exists (timesD (Num.const b) y)
  apply sigma_mono ht hb
  intro j l
  rw [←times_shift]
  exact Grid.scaled_mono (law j l) _

end FirstJump.Internal.Estimates
