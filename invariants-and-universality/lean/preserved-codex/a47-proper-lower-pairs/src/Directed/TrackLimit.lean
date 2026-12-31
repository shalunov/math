import Directed.TrackTriangle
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
variable {P₁ P₂ P₃ P₄ : Track M} {j₁ j₂ j₃ j₄ : N M}

def Tiny (P Q : Track M) (m t : N M) :=
  ∃ n, ∀ j l, n ≤ j → n ≤ l → ∀ i, i < m →
    closeCounts (P.num j i) (P.den j i) (Q.num l i) (Q.den l i) t

theorem tinyD (P Q : Track M) (t : N M) (m : Num A p) :
    IU823FO.D A (fun w => Tiny P Q (p w) t) := by
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let n := (Num.norm (V.last A)).up.up
  let j := (Num.norm (V.last A.up)).up
  let l := Num.norm (V.last A.up.up)
  apply IU823FO.D.imp (n.le j)
  apply IU823FO.D.imp (n.le l)
  apply IU823FO.D.allN
  let i := Num.norm (V.last A.up.up.up)
  exact (i.lt m.up.up.up.up).imp (closeCountsD (P.numD j.up i) (P.denD j.up i)
    (Q.numD l.up i) (Q.denD l.up i) (Num.const t))

theorem Together.uniform (p : Together P₁ P₂) (m t : N M) : Tiny P₁ P₂ m t := by
  apply IU823FO.D.ind (r:=fun m => Tiny P₁ P₂ m t)
    (tinyD _ _ _ (Num.norm (V.root M))) _ _ m
  · exact ⟨0,fun _ _ _ _ i h => (lt0 i h).elim⟩
  intro k ih
  obtain ⟨n,w⟩ := ih
  obtain ⟨b,s⟩ := p k t
  refine ⟨plus n b,fun j l x y i z => ?_⟩
  rcases ltS.mp z with rfl|u
  · exact s j l (ll (leQ _ _) x) (ll (leQ _ _) y)
  exact w j l (ll (leP _ _) x) (ll (leP _ _) y) i u

theorem Together.bound (p : Together P₁ P₂) (m : N M) :
    ∃ n, ∀ j l, n ≤ j → n ≤ l → Live P₁ j m → Live P₂ l m →
      totalBill P₁ P₂ j l m ≤ 1*pow m := by
  obtain ⟨n,t⟩ := p.uniform m (pow m)
  refine ⟨n,fun j l u v a b => ?_⟩
  have h : Inside (fun _ : N M => (1:N M)) := graph_exists (Num.const 1)
  have s := sigma_mono (n:=m) (bill_in P₁ P₂ j l (pow m)) h
    (fun i r => charge_close (a _ r) (b _ r) (pow_pos _) (t _ _ u v i r))
  change _ ≤ times m 1 at s
  rw [times_one] at s
  exact ll s (ll (le_of_lt (Cubical.depth_large m)) (Or.inl (by grind)))

theorem Together.limited (p : Together P₁ P₂) (a : ActiveTail P₁) (b : ActiveTail P₂) :
    LimitedBill P₁ P₂ := by
  refine ⟨1,fun m => ?_⟩
  obtain ⟨x,u⟩ := a m
  obtain ⟨y,v⟩ := b m
  obtain ⟨z,h⟩ := p.bound m
  refine ⟨plus z (plus x y),fun j l => ?_⟩
  have t := ll (leP _ _) l
  have w := ll (leQ _ _) l
  exact h j j t t (u j (ll (leP _ _) w)) (v j (ll (leQ _ _) w))

end Predictor

end Directed
