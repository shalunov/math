import MartinLR.Weighted.Maximal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {P : Real M → N M} {c₀ : Coins m} {U N₀ : N M → Real M → N M}
variable {J : N M → N M → Real M → Prop} {d₀ z₀ : N M}

def Indicators (J : N M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {X : Γ → Real M},
    Num A i → Num A j → RV A X → D A (fun z => J (i z) (j z) (X z))

theorem encounterD (c : Coins m) (n : N M) (d : Indicators J) :
    Scalar (encountered c n J) := by
  intro Γ A i y u r
  apply Num.cond (p:=fun z => ever c n (J (i z)) (y z)) _ (Num.const _) (Num.const _)
  let v := Num.norm (V.last A)
  exact D.exN (((Num.const _).le v).and ((v.le (Num.const _)).and (d u.up v r.up)))

/-- The model finite conditional width inequality. The denominator
of U is 2^d₀ and the cutoff is 1/z₀. Take z₀ = 3. -/
theorem conditional_width (f : Scalar U) (v : ∀ i, i < h → Window c₀.width (U i))
    (p : Measured P) (w : Window n P) (u : n ≤ c₀.width)
    (d : Indicators J) (a : ∀ i l, Local l (J i l))
    (q : ∀ i l x, i < h → n ≤ l → l ≤ c₀.width → J i l x →
      times m (pow d₀) ≤ times z₀ (cond c₀ (U i) l x))
    (price : ∀ x, partialSum U h x ≤ times (pow d₀) (pow s)) :
    dot c₀ (unionWidth c₀ n h J) P ≤ stretch (times z₀ (Energy.mass c₀ P)) s := by
  have r := maximal_width f v p w u (encounterD _ _ d) (fun i {_ _ _ _} l x => d (Num.const i) l x) a q price
  rw [←Grid.chain (pow d₀),Grid.chain z₀,times_comm z₀ (pow d₀),
    ←Grid.chain,Grid.chain z₀,times_comm z₀ (pow s),←Grid.chain (pow s),power_left s] at r
  exact strip_power _ r

/-- Numerator with common denominator 2^(2n). -/
def dyadicTerm (W : N M → Real M → N M) (n i : N M) :=
  scale (pow (ev (IU823FO.cut n i))) (W i)
def widthCost (W : N M → Real M → N M) (n : N M) :=
  partialSum (dyadicTerm W n) (S n)

theorem dyadicD (d : Scalar N₀) (n : N M) : Scalar (dyadicTerm N₀ n) := by
  intro Γ A i x u v
  let k := (Num.const n).cut u
  exact timesD (powD (k.add k)) (d u v)

theorem width_term (d : Scalar N₀) (r : Real M) (a : s ≤ n) :
    stretch (N₀ s r) (ev (IU823FO.cut n s)) ≤ widthCost N₀ n r := by
  have g : Inside (fun i => dyadicTerm N₀ n i r) :=
    graph_exists (dyadicD d n (Num.norm (V.root M)) (RV.const r))
  rw [←power_left]
  exact summand g (ltS.mpr a)

theorem geometric_cost (n i v : N M) (a : i ≤ n) :
    stretch (stretch v i) (ev (IU823FO.cut n i)) =
      times (stretch v n) (geometric (S n) i) := by
  obtain ⟨k,rfl⟩ := apart a
  rw [geometric,cutss,cut_plus,power_right,ev,stretch_assoc,stretch_assoc]

/-- Summing all dyadic cutoffs loses a factor of two, uniformly
in the model length. Combining this with conditional_width yields six. -/
theorem dyadic_width (c : Coins m) (p : Measured P) (d : Scalar N₀)
    (b : ∀ i, i ≤ n → dot c (N₀ i) P ≤ stretch z₀ i) :
    dot c (widthCost N₀ n) P ≤ stretch (ev z₀) (ev n) := by
  have a : Inside (fun i => dot c (dyadicTerm N₀ n i) P) :=
    graph_exists (dotScalar c (dyadicD d n) p (Num.norm (V.root M)))
  have h := geomIn (S n)
  rw [widthCost,dot_partial c (dyadicD d n) p]
  apply ll (b:=sigma (S n) (fun i => times (stretch z₀ n) (geometric (S n) i)))
  · apply sigma_mono a (mult_in h _)
    intro i e
    rw [dyadicTerm,dot_scale c _ (d.row _) p,power_left,←geometric_cost _ _ _ (ltS.mp e)]
    exact stretch_mono _ (b i (ltS.mp e))
  rw [sigma_times _ h]
  have l : sigma (S n) (geometric (S n)) ≤ pow (S n) := by
    rw [←geometric_sum]
    exact .inr (next _)
  have k := left_mono (stretch z₀ n) l
  rw [power_right,stretch_s,←stretch_add,←stretch_add,←stretch_assoc] at k
  exact k

end MartinLR.Weighted
