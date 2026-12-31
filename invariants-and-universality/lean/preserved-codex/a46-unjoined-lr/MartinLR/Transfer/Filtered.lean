import MartinLR.Transfer.Density
import MartinLR.Grid.Reservation

/-! Score (1), normalized on the mesh with e/256 equal to t.
The child predicate is evaluated at the child cut, not the parent. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Grid

open Schedule
namespace Filtered
variable {m n t : N M} {P Q T : N M → Prop} {F : Real M → N M}
  {c : Coins m}

def value (c : Coins m) (P Q : N M → Prop) (t : N M) (F : Real M → N M) (y : Real M) :=
  if score c P F y ≤ t then score c Q F y else 0

theorem defined (c : Coins m) (p : LocalPred M P) (q : LocalPred M Q)
    (t) (f : Measured F) : Measured (value c P Q t F) :=
  fun x => Num.cond ((scoreD c p f x).le (Num.const _)) (scoreD c q f x) (Num.const _)

theorem stable (c : Coins m) (p : LocalPred M P)
    (l : Window c.width F) : Window c.width (score c P F) := by
  intro x y e
  apply congrArg (Energy.mass c)
  funext z
  apply l
  intro i h
  rw [fill_bit p,fill_bit p,e _ h]

theorem local_value (c : Coins m) (p : LocalPred M P) (q : LocalPred M Q)
    (t) (l : Window c.width F) : Window c.width (value c P Q t F) := by
  intro x y e
  rw [value,value,stable c p l x y e,stable c q l x y e]

theorem at_child (c : Coins m) (p : LocalPred M P) (q : LocalPred M Q)
    (sub : ∀ i, P i → Q i) (t) (f : Measured F) (l : Window c.width F) (x) :
    score c P (value c P Q t F) x ≤ m*t := by
  have eq (y) : score c P F (fill P x y) = score c P F x := by
    apply congrArg (Energy.mass c)
    funext z
    apply congrArg F
    apply Real.by_bit
    intro i
    rw [fill_bit p,fill_bit p,fill_bit p]
    split <;> rfl
  by_cases b : score c P F x ≤ t
  · have h : score c P (value c P Q t F) x = score c P (score c Q F) x := by
      apply congrArg (Energy.mass c)
      funext y
      rw [value,eq,ite_eq_left b]
    rw [h,tower c p q sub f l]
    exact mul_lle _ b
  unfold score
  simp only [value,eq,ite_eq_right b]
  change m*(0:N M) ≤ m*t
  exact mul_lle _ (zle _)

theorem earlier (c : Coins m) (d : LocalPred M T) (p : LocalPred M P) (q : LocalPred M Q)
    (before : ∀ i, T i → P i) (sub : ∀ i, P i → Q i)
    (t) (f : Measured F) (l : Window c.width F) (x) :
    score c T (value c P Q t F) x ≤ m*t := by
  have z := bounded_score c d (scoreD c p (defined c p q t f)) (at_child c p q sub t f l) x
  rw [tower c d p before (defined c p q t f) (local_value c p q t l)] at z
  exact dropL (show 0 < m by rw [(c.full.card (look_in _)).eq (level_count _)]; exact pow_pos _) z


variable {K : Real M} {β ξ j : N M} {V : N M → Real M → N M}
    {a g : Fn M}

theorem fillCut {B : Γ → N M} {X Y : Γ → Real M} (K : Real M)
    (b : Num A B) (x : RV A X) (y : RV A Y) :
    RV A (fun z => fill (Cut.mask K (B z)) (X z) (Y z)) := by
  let i := Num.norm (V.last A)
  exact FnV.tape (t:=fun z i => if Cut.mask K (B z) i then IU823FO.bit (X z) i
    else IU823FO.bit (Y z) i) (Num.cond (Cut.belowD (RV.const _) b.up i.lo)
    (IU821FO.bitD x.up i) (IU821FO.bitD y.up i))

theorem vary (c : Coins m) (K : Real M) (d : Inside a) (s : Scalar V) :
    Scalar (fun i => score c (Cut.mask K (S (a i))) (V i)) := by
  intro Γ A I X i x
  exact massD c (f:=fun z y => V (I z) (fill (Cut.mask K (S (a (I z)))) (X z) y))
    (s i.up (fillCut K ((FnV.fixed d).call i).s.up x.up (Energy.pointD c (Num.norm (IU823FO.V.last _)))))

def values (c : Coins m) (K : Real M) (β : N M) (a : Fn M) (t : N M)
    (V : N M → Real M → N M) (i : N M) :=
  value c (Cut.mask K (S (a i))) (Cut.mask K β) t (V i)

theorem valuesD (c : Coins m) (K : Real M) (β t) (d : Inside a) (s : Scalar V) :
    Scalar (values c K β a t V) := by
  intro Γ A I X i x
  apply Num.cond ((vary c K d s i x).le (Num.const _)) _ (Num.const _)
  exact massD c (f:=fun z y => V (I z) (fill (Cut.mask K β) (X z) y))
    (s i.up (fillD (Cut.maskD _ _) x.up (Energy.pointD c (Num.norm (IU823FO.V.last _)))))

def sample (c : Coins m) (K : Real M) (β ξ : N M) (a : Fn M) (t : N M)
    (V : N M → Real M → N M) (x : Real M) (i r : N M) :=
  values c K β a t V i (fill (Cut.mask K (S ξ)) x (Energy.point c r))

/-- Manuscript (3) after the last filter of G, with any selection
routine and with a separate cut S (a i) for every child i. -/
theorem atom (c : Coins m) (k : Hyp.Full K) (b : Inside a)
    (v : Scalar V) (l : ∀ i, i < n → Window c.width (V i))
    (below : ∀ i, i < n → Cut.below K β (a i))
    (prior : ∀ i, i < n → ξ = a i ∨ Hyp.Lt K ξ (a i))
    (ht : 0 < t) (hn : 0 < n) (u : Inside g) (x)
    (test : ∀ r, r < m → g r = S j →
      16*t*n < sigma n (fun i => sample c K β ξ a t V x i r)) :
    16*tally (fun r => g r = S j) m ≤ m := by
  have d : Block.Table (sample c K β ξ a t V x) :=
    fun i r => valuesD c K β t b v i (fillD (Cut.maskD _ _) (RV.const _) (Energy.pointD c r))
  have z := Block.atom (n:=m) (j:=j) d u ht hn
  simp only [←Counting.mul_eq,Limit.mul_bridge] at z
  apply z _ test
  intro i hi
  have e : ∀ u, Cut.mask K (S ξ) u → Cut.mask K (S (a i)) u := by
    intro u hu
    rcases prior _ hi with rfl|h
    · exact hu
    exact Cut.sub k (Cut.before.mpr h) _ hu
  exact ll (earlier c (Cut.maskD _ _) (Cut.maskD _ _) (Cut.maskD _ _) e
    (Cut.sub k (below i hi)) t (v.row i) (l _ hi) x) (.inl (times_comm _ _))

end Filtered
end MartinLR.Transfer

