import MartinLR.Transfer.StrictScalar

/-! A closed binary graph for the clipped first-alternative shift.
At every precision it compares the appropriate faces of the three
dyadic cells. The two clipping endpoints impose one inequality each. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open Counting RR.Internal.Cubical BitOrder

namespace Affine
variable {a b y t r w : Real M} {d n j : N M}

def Cell (d x w y m : N M) : Prop :=
  (0 < y → d*y+w ≤ (d+1)*(x+1)) ∧
  (S y < m → (d+1)*x ≤ d*(y+1)+w+1)
def Clip (d : N M) (w x y : Real M) : Prop :=
  ∀ n, Cell d (rank x n) (rank w n) (rank y n) (pow n)

theorem input_separate {x z w u v m : N M}
    (p : Cell d x w u m) (q : Cell d z w v m) (l : 0 < u)
    (e : S v < m) (h : x+4 ≤ z) : u < v := by
  apply (total _ _).resolve_left
  intro g
  have left := p.1 l
  have right := q.2 e
  have a := monotone d g
  have b := monotone (d+1) h
  have t := zle d
  have s := (next (0:N M))
  change 0 < (1:N M) at s
  rw [show (d+1)*(x+4)=(d+1)*x+(d+d+d+d)+(1+1+1+1) by grind] at b
  rw [show d*(v+1)+w+1=d*v+d+w+1 by grind] at right
  rw [show (d+1)*(x+1)=(d+1)*x+d+1 by grind] at left
  grind

theorem separated (p : Clip d w a y) (q : Clip d w b t)
    (h : MartinLof r b) (v : MartinLof r t) (u : Before a b) : Before y t := by
  obtain ⟨i,j⟩ := gap_late (right_gap u h)
  obtain ⟨m,k⟩ := lower_late v
  obtain ⟨n,l⟩ := upper_late v
  let z := plus i (plus m n)
  have b := k z (ll (leP _ _) (leQ _ _))
  have c := l z (ll (leQ _ _) (leQ _ _))
  apply Classical.byContradiction
  intro no
  have e := lex_rank (of_not_before no) z
  exact nlt e (input_separate (p z) (q z) (tll b e) c (j z (leP _ _)))

theorem output_separate {x w u v m : N M} (c : 1 < d)
    (p : Cell d x w u m) (q : Cell d x w v m) (s : v<m) (h : u+4 ≤ v) : False := by
  have a := zle u
  have e := next (0:N M)
  change 0 < (1:N M) at e
  have l : 0 < v := by rw [show (4:N M)=1+1+1+1 by grind] at h; grind
  have b : S u < m := by
    rw [succ_add]
    rw [show (4:N M)=1+1+1+1 by grind] at h
    grind
  have left := p.2 b
  have right := q.1 l
  have z := monotone d h
  have w' := le_of_lt c
  rw [show d*(u+4)=d*u+(d+d+d+d) by grind] at z
  rw [show d*(u+1)+w+1=d*u+d+w+1 by grind] at left
  rw [show (d+1)*(x+1)=(d+1)*x+d+1 by grind] at right
  grind

theorem unique (c : 1<d) (p : Clip d w a y) (q : Clip d w a t)
    (v : MartinLof r t) : y = t := by
  rcases split_before y t with h|h|h
  · exact h
  · obtain ⟨i,l⟩ := gap_late (right_gap h v)
    exact (output_separate c (p i) (q i) (rank_bound _ _) (l i (refl _))).elim
  obtain ⟨i,l⟩ := gap_late (left_gap h v)
  exact (output_separate c (q i) (p i) (rank_bound _ _) (l i (refl _))).elim


def factor (j : N M) := pow (S (S j))
def stream (k : Fn M) (r : Real M) (j : N M) :=
  tape (fun b => bit r (k (S (cp j b))))
def graph (k : Fn M) (r a y : Real M) :=
  ∀ j, Clip (factor j) (stream k r j) (lane j a) (lane j y)

theorem factor_large (j : N M) : 1 < factor j :=
  llt (Sle.mpr (ltS.mpr (zle _))) (depth_large _)

theorem stream_bit {k : Fn M} (u : Inside k) (r : Real M) (j b) :
    bit (stream k r j) b = bit r (k (S (cp j b))) := by
  have g : Inside (fun i => bit r (k (S (cp j i)))) :=
    graph_exists (bitD (RV.const _) ((FnV.fixed u).call
      ((Num.const _).cp (Num.norm (V.root M))).s))
  rw [stream,g.bit_tape,bit_bool]

theorem strict (o : BitOrder M) (k : Fn M) (r u : Real M) :
    Pool.StrictAtRandom o.rows u (graph k r) := by
  intro a b y t rb rt h p q
  apply increasing h
  · intro i _ e
    have f := p i
    rw [e] at f
    exact unique (factor_large i) f (q i) (random_lane rt i)
  exact fun i _ => separated (p i) (q i) (random_lane rb i) (random_lane rt i)
theorem reference {k : Fn M} {u : Real M} (p : graph k r a y) (q : graph k r a t)
    (rt : MartinLof u t) : y=t := by
  apply Real.by_bit
  intro n
  have e := unique (factor_large _) (p (lo n)) (q _) (random_lane rt _)
  rw [← full_pair n,← lane_bit,← lane_bit,e]

end Affine
end MartinLR.Transfer
