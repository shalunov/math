import MartinLR.Grid.Parameters
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

/- Finite rows padded with zero weights to A leaves and zero
    probabilities to W words. Fixed slots are indexed by j*W+k.
    The probabilities and lengths need not be common across leaves. -/
namespace Layout
variable (L : Layout M) (B : Book M)
variable {ω : N M → Fn M} {p : N M → N M → Fn M} {A' W H R Q : N M}

theorem leaf_cap
    (s : B.slots = A'*W)
    (w : Matrix ω)
    (b : ∀ i, i < L.size → sigma A' (ω i) ≤ R)
    (u : ∀ i, i < L.size → ∀ j, j < A' → Inside (p i j))
    (v : ∀ i, i < L.size → ∀ j, j < A' → sigma W (p i j) ≤ H*Q)
    (e : ∀ i, i < L.size → ∀ j, j < A' → ∀ k, k < W →
       B.weight i (j*W+k) = ω i j * p i j k)
    (i : N M) (hi : i < L.size) :
    sigma B.slots (B.weight i) ≤ H*(R*Q) := by
  have a := Matrix.row (f:=B.weight) B.wt i
  have h := w.row i
  rw [s,←sum_blocks a]
  have g : sigma A' (fun j => ω i j*(H*Q)) ≤ H*(R*Q) := by
    rw [sum_rmul h]
    exact ll (mul_rle (b i hi) _) (Or.inl (by grind))
  apply ll _ g
  apply sigma_mono (block_in a _) (fnProd h (inside_const _))
  intro j hj
  have z := u i hi j hj
  have d := sigma_eq (shift_in a (j*W)) (fnProd (inside_const (ω i j)) z) (e i hi j hj)
  unfold block
  rw [d,sum_lmul _ z]
  exact mul_lle _ (v i hi j hj)

/-- The code function π gives the actual candidate prefix per leaf.
    No uniformity of π across streams is needed for this implication. -/
theorem leaf_fits {π : N M → Fn M}
    (s : B.slots = A'*W) (u : Inside f) (v : ∀ i, i < L.size → f i ≤ q)
    (r : ∀ i, i < L.size → Inside (fun j => ω i j * p i j (π i j)))
    (b : ∀ i, i < L.size → f i ≤ sigma A' (fun j => ω i j * p i j (π i j)))
    (h : ∀ i, i < L.size → ∀ j, j < A' → ω i j * p i j (π i j) ≠ 0 →
       π i j < W ∧
       B.weight i (j*W+π i j) = ω i j * p i j (π i j) ∧
       ∀ k, B.trace (cp i (j*W+π i j)) k = if k < i then f k else 0) :
    L.Fits B q f := by
  refine ⟨u,v,fun i hi => ?_⟩
  have t := match_in B u i
  rw [s,←sum_blocks t]
  apply ll (b i hi)
  apply sigma_mono (r i hi) (block_in t _)
  intro j hj
  by_cases z : ω i j * p i j (π i j) = 0
  · rw [z];exact zle _
  obtain ⟨k,a,e⟩ := h i hi j hj z
  have d : B.trace (cp i (j*W+π i j)) = earlier f i := funext e
  have y := sum_at (shift_in t (j*W)) k
  have eq : credited B f i (j*W+π i j) = ω i j * p i j (π i j) :=
    (ite_eq_left d).trans a
  exact ll (Or.inl eq.symm) y

theorem nonempty (u : Inside f) (a : L.width i * q < t * block f (L.width i) j) :
    ∃ k, k < L.width i ∧ 0 < f (j*L.width i+k) := by
  apply Classical.byContradiction
  intro z
  have g := sum_cap (shift_in u (j*L.width i)) (n:=L.width i) (x:=0)
    (fun k h => (total _ _).resolve_right fun v => z ⟨k,h,v⟩)
  rw [←mul_eq _ 0,times_zero] at g
  have p := mul_lle t g
  rw [←mul_eq _ 0,times_zero] at p
  exact nlt (ll p (zle _)) a
end Layout

namespace Plan
variable (p : Plan M) (B : Layout.Book M)

def Selected (w j l a : N M) :=
  ¬Collision p.layout.Shared p.trials w ∧ j < p.trials ∧
    p.layout.Pick (look w j) l a

/-- Finite density theorem with the manuscript parameters, covering all
    internal candidates simultaneously and including the discard rule. -/
theorem density (hq : 0 < q)
    (cap : ∀ i, i < p.layout.size → sigma B.slots (B.weight i) ≤ p.H*q) :
    let L := p.layout
    let Bad := L.Exception B q p.inverse p.trials
    LocalPred M Bad ∧
    pow (6*p.s) * totalWords L.atoms p.trials (fun w => bit (Bad w)) ≤
      2 * volume L.atoms p.trials ∧
    ∀ w, Box p.trials L.atoms w → ¬Bad w →
      (p.inverse * sigma L.size (fun x => bit (L.Occupied p.trials w x)) < 4*L.size) ∧
      (∀ i j x, i < p.trials → j < p.trials →
         L.Covers (look w i) x → L.Covers (look w j) x → i = j) ∧
      ∀ f : Fn M, L.Fits B q f → 12*(L.size*q) < p.inverse*sigma L.size f →
        ∃ j l a, p.Selected w j l a ∧ ∀ k, k < L.fan →
          L.width l*q < p.inverse * block f (L.width l) (a*L.fan+k) ∧
          ∃ y, y < L.width l ∧ 0 < f ((a*L.fan+k)*L.width l+y) := by
  refine ⟨p.layout.exceptionD B _ _ _, p.bad_count B hq cap,fun w hw zw => ?_⟩
  have g := p.layout.uniform B p.room zw
  refine ⟨p.occupied hw,fun _ _ _ => p.layout.disjoint g.1,?_⟩
  intro f v r
  obtain ⟨j,hj,o⟩ := g.2 f v r
  obtain ⟨l,a,e,h⟩ := p.layout.chunk_wins.mp o
  exact ⟨j,l,a,⟨g.1,hj,e⟩,fun k hk => ⟨h k hk,p.layout.nonempty v.1 (h k hk)⟩⟩
end Plan

end MartinLR.Grid
