import MartinLR.Grid.Tickets
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 235000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Issue
open Computes
variable {p s : N M} {E : Entries M} {X : Real M}

theorem ticket_bound (u : Computes (IU823FO.bit X) f) (h : Sound E f) (s k p m : N M) :
    S k*S (S k)*sigma m (pay f s k p) ≤ size (E.Path s (S k) p) s := by
  have v : Inside (pay f s k p) := (payPC u (kon _) (kon _) (kon _) ident).1
  by_cases b : active (read f s k p)
  · let l := lengthOf (read f s k p)
    let x := price k (depthOf (read f s k p)) s
    let g := fun i => if l = i then x else 0
    have y : Inside g :=
      graph_exists (Num.cond ((Num.const l).eq (Num.norm (V.root M))) (Num.const _) (Num.const _))
    have eq : sigma m (pay f s k p) = sigma m g := by
      apply sigma_eq v y
      intro i _
      unfold pay
      dsimp only
      by_cases w : l = i
      · rw [ite_eq_left (And.intro b w)]
        exact (ite_eq_left w).symm
      rw [ite_eq_right (fun q => w q.2)]
      exact (ite_eq_right w).symm
    rw [eq]
    have w : sigma m g ≤ x := by
      have a : sigma (S (m+l)) g = x :=
        singleton_sum _ _ _ (ltS.mpr (leQ _ _))
      exact ll (Weighted.sigma_grow y (ll (leP _ _) (le_of_lt (next _)))) (.inl a)
    exact ll (mul_lle _ w) (rate h b)
  have zero : sigma m (pay f s k p) = sigma m (fun _ => 0) := by
    apply sigma_eq v (inside_const _)
    intro i _
    exact ite_eq_right (fun q => b q.1)
  rw [zero,sum_const,←mul_eq m,times_zero,←mul_eq,times_zero]
  exact zle _

theorem budget (u : Computes (IU823FO.bit X) f) (h : Sound E f) (m s : N M) :
    sigma m (fun n => issued f n s) ≤ pow s := by
  let W := fun n k => row f s k n
  have d : Matrix W := fun n k => rowD u (Num.const _) k n
  change sigma m (fun n => sigma s (W n)) ≤ pow s
  rw [interchange d]
  apply history_budget E s (flip_total d m)
  intro k _
  let V := fun n p => pay f s k p n
  have e : Matrix V := fun n p => payD u (Num.const _) (Num.const _) p n
  refine ⟨s,?_⟩
  change S k*S (S k)*sigma m (fun n => sigma s (V n)) ≤ _
  rw [interchange e,←sum_lmul _ (flip_total e m)]
  exact sigma_mono (fnProd (inside_const _) (flip_total e m))
    (sizes_in (E.pathD _ _) _) (fun p _ => ticket_bound u h s k p m)

/-- Actual weighted-ranks interface for one tape. -/
theorem semimeasure (u : Computes (IU823FO.bit X) f) (h : Sound E f) :
    Weighted.Semimeasure X (issued f) := by
  refine ⟨issuedPC u,fun n => ?_,issued_up u h,budget u h⟩
  exact sigma0 (rowPC u (kon _) ident (kon _)).1

def Replay (f g : Fn M) (n : N M) :=
  ∀ s k p, active (read f s k p) → lengthOf (read f s k p) = n →
    read f s k p = read g s k p

theorem replay_pay (a : Replay f g n) (b : Replay g f n) (s k p : N M) :
    pay f s k p n = pay g s k p n := by
  unfold pay
  dsimp only
  split
  next v => rw [a _ _ _ v.1 v.2];exact (ite_eq_left (by rw [←a _ _ _ v.1 v.2];exact v)).symm
  next v =>
    symm
    apply ite_eq_right
    intro w
    rw [←b _ _ _ w.1 w.2] at v
    exact v w

theorem replay (a : Replay f g n) (b : Replay g f n) (s : N M) :
    issued f n s = issued g n s := by
  unfold issued row
  simp only [replay_pay a b]

theorem realized (u : Computes (IU823FO.bit X) f) (l : k < s) (v : p < s)
    (e : read f s k p = cp 1 (cp n d)) :
    price k d s ≤ issued f n s := by
  apply ll _ (Weighted.summand (rowPC u (kon s) ident (kon n)).1 l)
  apply ll _ (Weighted.summand (payPC u (kon s) (kon k) ident (kon n)).1 v)
  simp only [pay,e,active,lengthOf,depthOf,lo_cp,hi_cp,and_self,ite_true]
  exact refl _

theorem actual (u : Computes (IU823FO.bit X) f) (l : k < s) (v : p < s)
    (e : read f s k p = cp 1 (cp n d)) (b : factor k d ≤ pow s) :
    pow s ≤ 2*issued f n s*(S k*S (S k)*pow d) :=
  ll (half b) (mul_rle (mul_lle _ (realized u l v e)) _)

end Schedule.Issue

end MartinLR.Grid
