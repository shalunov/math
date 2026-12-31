import MartinLR.Grid.Width
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Catalogue
variable (H : Catalogue w) {D A₀ T T' : Real M} {L J : Fn M}

def allTimes (X A₀ T : Real M) (n j b : N M) :=
  ∃ l, n ≤ l ∧ H.admits X A₀ T n j l b

/-- b is the exponent of the dyadic cutoff. Q is the numerator of
the all-time bound, with common denominator q on this finite range. -/
def Data (X A₀ T D : Real M) (clock b Q : Fn M) (q m : N M) :=
  ∀ n, 0 < n → n < m → n ≤ clock n ∧ b n ≤ n ∧
    H.admits X A₀ T n (b n) (clock n) (Cyl D n) ∧
    ∀ j, j ≤ n → q*count (H.allTimes X A₀ T n j) ≤ Q n*(pow j*pow j)

def expense (b Q : Fn M) (q n : N M) := q*pow (b n) + Q n

/-- The integer-cleared form of (1)-(2) on every initial segment.
The constant is uniform in the horizon and stage. The allowed finite
witnesses need not be computed from the marked row or from w. -/
def Inputs (X A₀ T D : Real M) (clock : Fn M) :=
  ∀ P : Weighted.Table M, Weighted.Effective w P →
    (∀ Z, Weighted.Semimeasure (join w Z) (fun n s => P (Cyl Z n) s)) →
    ∃ c, ∀ m, ∃ (q : N M) (b Q : Fn M), 0 < q ∧ Inside b ∧ Inside Q ∧
      H.Data X A₀ T D clock b Q q m ∧
      ∀ s, sigma m (fun n => P (Cyl X n) s*expense b Q q n) ≤ c*pow s*q

theorem expenseIn (u : Inside f) (v : Inside g) (q : N M) : Inside (expense f g q) :=
  fnPlus (fnProd (inside_const _) (graph_exists
    (powD ((FnV.fixed u).call (Num.norm (V.root M)))))) v

def row (X A₀ T : Real M) (clock b Q : Fn M) (n : N M) : Row M where
  n := n
  inspect := clock n
  chosen := b n
  numerator := Q n
  H := H.admits X A₀ T n
  graph := H.graph X A₀ T (Num.const n)

theorem valid {H : Catalogue w} {clock b Q : Fn M}
    (v : H.Data X A₀ T D clock b Q q m) (l : 0 < n) (u : n < m) :
    (H.row X A₀ T clock b Q n).Valid D q := by
  obtain ⟨a,p,y,g⟩ := v n l u
  refine ⟨a,p,y,fun _ _ _ h => h.1,fun j z => ?_⟩
  have eq : (H.row X A₀ T clock b Q n).Ever j = H.allTimes X A₀ T n j :=
    funext fun _ => propext (and_iff_right z)
  rw [eq]
  exact g j z
end Catalogue

def restrictCost (m : N M) (f : Fn M) (i : N M) := if i < m then f i else 0
theorem restrictIn (u : Inside f) (m : N M) : Inside (restrictCost m f) :=
  let i := Num.norm (V.root M)
  graph_exists (Num.cond (i.lt (Num.const _)) ((FnV.fixed u).call i) (Num.const _))

theorem clipped {W : Weighted.Table M} (a : Weighted.Semimeasure U W)
    (u : Inside f) (c : ∀ s, sigma m (fun n => W n s*f n) ≤ b*pow s*q) :
    Issue.FiniteCost W (restrictCost m f) b q := by
  intro n s
  have r := (a.comp.read ident (kon s)).1
  have v := fnProd r (restrictIn u m)
  have y : sigma m (fun n => W n s * restrictCost m f n) =
      sigma m (fun n => W n s * f n) := by
    apply sigma_eq v (fnProd r u)
    intro i l
    rw [restrictCost,ite_eq_left l]
  rcases total n m with l|l
  · exact ll (Weighted.sigma_grow v l) (ll (.inl y) (c s))
  have t : sigma n (fun i => W i s * restrictCost m f i) =
      sigma m (fun i => W i s * restrictCost m f i) := by
    obtain ⟨j,rfl⟩ := apart (le_of_lt l)
    apply D.ind (r:=fun j => sigma (m+j) (fun i => W i s * restrictCost m f i) =
      sigma m (fun i => W i s * restrictCost m f i)) _ _ _ j
    · let i := Num.norm (V.root M)
      exact (sigmaD ((Num.const _).add i) (FnV.fixed v)).eq (Num.const _)
    · rw [show m+0 = m from p0 _]
    intro i ih
    rw [show m+S i = S (m+i) from ps _ _,sigmaS v,ih,restrictCost,
      ite_eq_right (show ¬m+i < m from nlt (leP _ _)),←mul_eq _ 0,times_zero,p0]
  rw [t,y];exact c s
end Schedule.Replay
end MartinLR.Grid
