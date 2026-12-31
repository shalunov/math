import MartinLR.Transfer.StrictScalar
import MartinLR.Grid.Sums

/-! Conditional integral in integer cells. The normalizer is the
average weight per output cell. Every inequality is closed, so both
binary expansions are retained on changing rows. -/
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


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

def Cell (c : N M) (f : Fn M) (x y : N M) :=
  sigma y f ≤ (x+1)*c ∧ x*c ≤ sigma (S y) f

theorem prefix_le (d : Inside f) (h : u ≤ v) : sigma u f ≤ sigma v f := by
  obtain ⟨k,rfl⟩ := apart h
  rw [plus_eq,sum_join d]
  exact leP _ _

theorem gap {k : N M} (d : Inside f) (a : u+k ≤ v) (b : v ≤ n)
    (low : ∀ j, j < n → c ≤ 3*f j) :
    3*sigma u f + k*c ≤ 3*sigma v f := by
  have r : Inside (fun j => f (u+j)) :=
    graph_exists ((FnV.fixed d).call ((Num.const _).add (Num.norm (V.root M))))
  have l : k*c ≤ 3*sigma k (fun j => f (u+j)) := by
    rw [←sum_lmul _ r]
    exact sigma_mono (inside_const _) (fnProd (inside_const _) r)
      (fun j hj => low _ (tll (strictR _ hj) (ll a b)))
  apply ll _ (mul_lle 3 (prefix_le d a))
  rw [sum_join d,show 3*(sigma u f+sigma k (fun j => f (u+j)))=
    3*sigma u f+3*sigma k (fun j => f (u+j)) by grind]
  exact monoR _ l

theorem step (d : Inside f) (p : 0 < c) (h : Cell c f x u)
    (e : Cell c f z v) (b : f v ≤ 3*c) (l : x+5 ≤ z) : u < v := by
  apply (total _ _).resolve_left
  intro r
  have s := ll (prefix_le d r) h.1
  have w := ll (mul_rle l c) e.2
  rw [sigmaS d,plus_eq] at w
  have q := ll w (sum_mono s b)
  rw [plus_eq,show (x+1)*c+3*c = (x+4)*c by grind] at q
  exact nlt q (mul_rlt (show x+4<x+5 from strictR x (next 4)) p)

theorem strict_step (d : Inside f) (p : 0 < c) (h : Cell c f x u)
    (e : Cell c f x v) (b : v ≤ n) (low : ∀ j, j < n → c ≤ 3*f j)
    (l : u+5 ≤ v) : False := by
  have z := gap (k:=4) d (show S u + 4 ≤ v by rw [succ_add,show u+1+4=u+5 by grind]; exact l) b low
  have s := ll (sum_mono (mul_lle 3 h.2) (refl _)) (ll z (mul_lle 3 e.1))
  rw [plus_eq,show 3*(x*c)+4*c=(3*x+4)*c by grind,
      show 3*((x+1)*c)=(3*x+3)*c by grind] at s
  exact nlt s (mul_rlt (show 3*x+3<3*x+4 from strictR _ (next 3)) p)

theorem late (n : N M) (h : ∃ i, S (rank a i) < rank b i) :
    ∃ m, n ≤ m ∧ rank a m + 5 ≤ rank b m := by
  obtain ⟨i,g⟩ := gap_late h
  let k := n+i
  refine ⟨S k,ll (leP _ _) (le_of_lt (next _)),?_⟩
  have e : rank a k + 4 ≤ rank b k := g _ (leQ _ _)
  have u := (rank_interval a k).2
  have v := (rank_interval b k).1
  simp only [ev,plus_eq,succ_add] at u v ⊢
  have w := zle (1:N M)
  rw [show (4:N M)=1+1+1+1 by grind] at e
  rw [show (5:N M)=1+1+1+1+1 by grind]
  grind


structure Law (M : Model.{u}) where
  depth : N M
  den : N M
  w : N M → Fn M
  pos : 0 < den
  defined : ∀ n, Inside (w n)
  low : ∀ n, depth ≤ n → ∀ i, i < pow n → den ≤ 3*w n i
  high : ∀ n, depth ≤ n → ∀ i, i < pow n → w n i ≤ 3*den

def Integral (L : Law M) (a y : Real M) :=
  ∀ n, L.depth ≤ n → Cell L.den (L.w n) (rank a n) (rank y n)

variable {L : Law M}
theorem separated (p : Integral L a y) (q : Integral L b t)
    (h : MartinLof r b) (u : Before a b) : Before y t := by
  obtain ⟨i,z,g⟩ := late L.depth (right_gap u h)
  exact Classical.byContradiction fun e =>
    nlt (lex_rank (of_not_before e) i) (step (L.defined i) L.pos
      (p i z) (q i z) (L.high i z _ (rank_bound _ _)) g)

theorem unique (p : Integral L a y) (q : Integral L a t)
    (h : MartinLof r t) : y = t := by
  rcases split_before y t with e|e|e
  · exact e
  · obtain ⟨i,z,g⟩ := late L.depth (right_gap e h)
    exact (strict_step (L.defined i) L.pos (p i z) (q i z)
      (le_of_lt (rank_bound _ _)) (L.low i z) g).elim
  obtain ⟨i,z,g⟩ := late L.depth (left_gap e h)
  exact (strict_step (L.defined i) L.pos (q i z) (p i z)
    (le_of_lt (rank_bound _ _)) (L.low i z) g).elim

/-- None is a literal copy, as required even on ambiguous inputs. -/
def Relation (L : Option (Law M)) (a y : Real M) :=
  match L with
  | none => a = y
  | some l => Integral l a y

def graph (F : Real M → N M → Option (Law M)) (a y : Real M) :=
  ∀ i, Relation (F y i) (lane i a) (lane i y)

variable {o : BitOrder M} {F : Real M → N M → Option (Law M)}
def Triangular (o : BitOrder M) (F : Real M → N M → Option (Law M)) :=
  ∀ i y t, o.Same i y t → F y i = F t i

theorem locality (h : Triangular o F) (u : graph F a y) (v : graph F b t)
    (t' : MartinLof r t) (i : N M) (s : o.Same i y t) (e : lane i a = lane i b) :
    lane i y = lane i t := by
  have w := u i
  have w' := v i
  rw [e,h i y t s] at w
  cases eq : F t i with
  | none =>
    rw [eq,Relation] at w w'
    exact w.symm.trans w'
  | some l =>
    rw [eq,Relation] at w w'
    exact unique w w' (random_lane t' i)

theorem reference (h : Triangular o F) (u : graph F a y) (v : graph F a t)
    (t' : MartinLof r t) : y = t :=
  unique_rows o (fun i s => locality h u v t' i s rfl)

theorem strict (h : Triangular o F) (r : Real M) :
    Pool.StrictAtRandom o.rows r (graph F) := by
  intro a b y t rb rt e p q
  apply increasing e (locality h p q rt)
  intro i s d
  have w := p i
  have w' := q i
  rw [h i y t s] at w
  cases eq : F t i with
  | none =>
    rw [eq,Relation] at w w'
    rwa [←w,←w']
  | some l =>
    rw [eq,Relation] at w w'
    exact separated w w' (random_lane rb i) d

end CDF
end MartinLR.Transfer

