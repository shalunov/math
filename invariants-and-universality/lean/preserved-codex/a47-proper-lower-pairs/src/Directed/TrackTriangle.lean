import Directed.Track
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

theorem total_triangle (p : Live P₁ j₁ m) (q : Live P₂ j₂ m) (r : Live P₃ j₃ m) :
    totalBill P₁ P₃ j₁ j₃ m ≤ 2*(totalBill P₁ P₂ j₁ j₂ m + totalBill P₂ P₃ j₂ j₃ m + m*2) := by
  let b := bill P₁ P₂ j₁ j₂ (pow m)
  let c := bill P₂ P₃ j₂ j₃ (pow m)
  have v : Inside b := bill_in _ _ _ _ _
  have w : Inside c := bill_in _ _ _ _ _
  have o : Inside (fun _ : N M => (2:N M)) := graph_exists (Num.const 2)
  let d := fun i => plus (b i) (c i)
  let e := fun i => plus (d i) 2
  let n := Num.norm (V.root M)
  have s : Inside d := graph_exists (((FnV.fixed v).call n).add ((FnV.fixed w).call n))
  have t : Inside e := graph_exists (((FnV.fixed s).call n).add (Num.const _))
  have y : Inside (fun i => times 2 (e i)) :=
    graph_exists (timesD (Num.const _) ((FnV.fixed t).call n))
  have z := sigma_mono (n:=m) (bill_in P₁ P₃ j₁ j₃ (pow m)) y
    (fun i l => charge_triangle _ _ _ _ _ _ _ (p i l) (q i l) (r i l))
  rw [Energy.sigma_times _ t,show sigma m e = _ from sigma_add s o m,
    show sigma m d = _ from sigma_add v w m] at z
  exact z

theorem combine_bill (p : Live P₁ j₁ m) (q : Live P₂ j₂ m) (r : Live P₃ j₃ m)
    (u : totalBill P₁ P₂ j₁ j₂ m ≤ α*pow m) (v : totalBill P₂ P₃ j₂ j₃ m ≤ β*pow m) :
    totalBill P₁ P₃ j₁ j₃ m ≤ (2*(α+β+2))*pow m := by
  have t := total_triangle p q r
  have y := le_of_lt (Cubical.depth_large m)
  apply ll t
  have z := mul_lle 2 (sum_mono (sum_mono u v) (mul_rle y 2))
  simp only [plus_eq] at z
  apply ll z
  exact Or.inl (by grind)

theorem LimitedBill.trans (p : ActiveTail P₁) (q : ActiveTail P₂) (r : ActiveTail P₃)
    (u : LimitedBill P₁ P₂) (v : LimitedBill P₂ P₃) : LimitedBill P₁ P₃ := by
  obtain ⟨a,f⟩ := u
  obtain ⟨b,g⟩ := v
  refine ⟨2*(a+b+2),fun m => ?_⟩
  obtain ⟨i,t⟩ := f m
  obtain ⟨j,w⟩ := g m
  obtain ⟨x,c⟩ := p m
  obtain ⟨y,d⟩ := q m
  obtain ⟨z,e⟩ := r m
  refine ⟨plus (plus i j) (plus x (plus y z)),fun l s => ?_⟩
  have a := ll (leP _ _) s
  have b := ll (leQ _ _) s
  have k := ll (leQ _ _) b
  exact combine_bill (c _ (ll (leP _ _) b)) (d _ (ll (leP _ _) k)) (e _ (ll (leQ _ _) k))
    (t _ (ll (leP _ _) a)) (w _ (ll (leQ _ _) a))

end Predictor

end Directed
