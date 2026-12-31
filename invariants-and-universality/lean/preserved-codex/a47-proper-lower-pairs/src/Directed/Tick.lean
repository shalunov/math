import Directed.Determinant
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800

def diff (a b : N M) := plus (IU823FO.cut a b) (IU823FO.cut b a)

theorem diffD (r : Num A p) (s : Num A q) : Num A (fun w => diff (p w) (q w)) :=
  (r.cut s).add (s.cut r)

theorem diff_spec (a b : N M) : a = b + diff a b ∨ b = a + diff a b := by
  rcases total a b with e|e
  · right
    unfold diff
    rw [(IU823FO.cut_le _ _).mpr e,zp]
    obtain ⟨i,rfl⟩ := apart e
    rw [Listing.cut_plus];rfl
  left
  unfold diff
  rw [(IU823FO.cut_le _ _).mpr (le_of_lt e),p0]
  obtain ⟨i,rfl⟩ := apart (le_of_lt e)
  rw [Listing.cut_plus];rfl

def units (x y : N M) := pred (Product.after x y)

theorem unitsD (r : Num A p) (s : Num A q) : Num A (fun w => units (p w) (q w)) :=
  (Product.afterD r s).pred

theorem units_spec (x : N M) (e : 0 < γ) :
    units x γ * γ ≤ x ∧ x < units x γ * γ + γ := by
  obtain ⟨v,h⟩ := Product.after_spec x e
  unfold units
  rcases casesN (Product.after x γ) with p|⟨r,p⟩
  · rw [p,times0] at v
    exact (lt0 _ v).elim
  rw [p,pred_s]
  rw [p,timesS] at v h
  rw [plus_eq,plus_eq,MartinLR.Grid.mul_eq] at h
  exact ⟨by grind only,v⟩

/-- Integer lower approximation to W times the squared difference
between the two conditional probabilities for the left child. -/
def tick (a b c d W : N M) :=
  let n := diff (a*d) (b*c)
  let r := (a+b)*(c+d)
  units (n*n*W) (r*r)

theorem tickD {u v w : Γ → N M} (a : Num A p) (b : Num A q)
    (c : Num A u) (d : Num A v) (r : Num A w) :
    Num A (fun z => tick (p z) (q z) (u z) (v z) (w z)) :=
  let n := diffD (timesD a d) (timesD b c)
  let y := timesD (a.add b) (c.add d)
  unitsD (timesD (timesD n n) r) (timesD y y)

theorem tick_spec (a b c d W : N M) (e : 0 < (a+b)*(c+d)) :
    let n := diff (a*d) (b*c)
    let r := (a+b)*(c+d)
    tick a b c d W * (r*r) ≤ n*n*W ∧ n*n*W < tick a b c d W * (r*r) + r*r :=
  units_spec _ (mul_pos e e)

end Predictor

end Directed
