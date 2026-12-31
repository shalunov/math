import MartinLR.Grid.Tower
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 130000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
variable {P Q : N M → Prop} {F : Real M → N M} {V : N M → Real M → N M}
variable (c : Coins m)
def totalScore (n : N M) (V : N M → Real M → N M) (x : Real M) := sigma n (fun i => V i x)

theorem scalar_in (u : Scalar V) (x : Real M) : Inside (fun i => V i x) :=
  graph_exists (u (Num.norm (IU823FO.V.root M)) (RV.const x))

theorem totalMeasured (u : Scalar V) (n : N M) : Measured (totalScore n V) :=
  fun {_ _ X} x => sigmaD (F:=fun z i => V i (X z)) (Num.const _)
    (u (Num.norm (IU823FO.V.last _)) x.up)

theorem totalWindow (u : Scalar V) (l : ∀ i, i < n → Window d (V i)) :
    Window d (totalScore n V) :=
  fun x y h => sigma_eq (scalar_in u x) (scalar_in u y) (fun i hi => l i hi _ _ h)

theorem total_conditioned (p : LocalPred M P) (u : Scalar V) (n : N M) (x : Real M) :
    score c P (totalScore n V) x = sigma n (fun i => score c P (V i) x) := by
  let W := fun j i => V i (fill P x (Energy.point c j))
  have h : Matrix W := fun j i => u i (fillD p (RV.const _) (Energy.pointD c j))
  exact interchange h m n

theorem bounded_score (p : LocalPred M P) (u : Measured F)
    (b : ∀ x, F x ≤ q) (x : Real M) : score c P F x ≤ m*q := by
  have e : Inside (fun i => F (fill P x (Energy.point c i))) :=
    graph_exists (u (fillD p (RV.const x) (Energy.pointD c (Num.norm (IU823FO.V.root M)))))
  exact sum_cap e (n:=m) (fun _ _ => b _)

theorem total_bound (p : LocalPred M P) (u : Scalar V)
    (b : ∀ x, sigma n (fun i => V i x) ≤ q) (x : Real M) :
    sigma n (fun i => score c P (V i) x) ≤ m*q := by
  rw [←total_conditioned c p u]
  exact bounded_score (F:=totalScore n V) c p (totalMeasured u n) b x

theorem zeroCut (F : Real M → N M) (x : Real M) :
    score c (fun _ => False) F x = Energy.mass c F := by
  have e (y) : fill (fun _ => False) x y = y := by
    apply Real.by_bit
    intro i
    have p : LocalPred M (fun _ => False) :=
      fun _ => (((Num.const (0:N M)).eq (Num.const 0)).neg).congr
        (fun _ => iff_of_false (not_not.mpr rfl) id)
    rw [fill_bit (P:=fun _ => False) p,ite_eq_right (fun z => z)]
  unfold score
  simp only [e]

theorem fullCut (F : Real M → N M) (x : Real M) :
    score c (fun _ => True) F x = m*F x := by
  have e (y) : fill (fun _ => True) x y = x := by
    apply Real.by_bit
    intro i
    have p : LocalPred M (fun _ => True) :=
      fun _ => ((Num.const (0:N M)).eq (Num.const 0)).congr
        (fun _ => iff_of_true rfl trivial)
    rw [fill_bit (P:=fun _ => True) p,ite_eq_left trivial]
  unfold score
  simp only [e]
  rfl

def weighted (n : N M) (f : Fn M) (V : N M → Real M → N M) :=
  totalScore n (fun i x => f i * V i x)

theorem scalar_weight (u : Inside f) (v : Scalar V) :
    Scalar (fun i x => f i * V i x) :=
  fun i x => timesD ((FnV.fixed u).call i) (v i x)

/-- Finite-depth form of the score formula. With leaf weights in
    common units and m equally likely fair continuations the score is
    divided by m times the parent length. -/
theorem weighted_score (p : LocalPred M P) (u : Inside f) (v : Scalar V)
    (n : N M) (x : Real M) :
    score c P (weighted n f V) x = sigma n (fun i => f i * score c P (V i) x) := by
  unfold weighted
  rw [total_conditioned c p (scalar_weight u v)]
  apply congrArg (sigma n)
  funext k
  have h : Inside (fun i => V k (fill P x (Energy.point c i))) :=
    graph_exists (v (Num.const _) (fillD p (RV.const _) (Energy.pointD c (Num.norm (IU823FO.V.root M)))))
  exact sum_lmul (f k) h m

theorem weighted_tower (p : LocalPred M P) (q : LocalPred M Q)
    (sub : ∀ i, P i → Q i) (u : Inside f) (v : Scalar V)
    (l : ∀ i, i < n → Window c.width (V i)) (x : Real M) :
    score c P (score c Q (weighted n f V)) x =
      m * sigma n (fun i => f i * score c P (V i) x) := by
  rw [←weighted_score c p u v]
  exact tower (F:=weighted n f V) c p q sub
    (totalMeasured (scalar_weight u v) _) (totalWindow (scalar_weight u v)
      (fun i hi a b e => congrArg (fun z => f i*z) (l i hi a b e))) x

end Schedule

end MartinLR.Grid
