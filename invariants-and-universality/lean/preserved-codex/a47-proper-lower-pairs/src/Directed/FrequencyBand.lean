import Directed.FrequencyGrid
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
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}

def Band (V : Real M → Prop) (E : Real M → Prop) (α β L : N M) :=
  let t := size V L
  let y := β * size (meet V E) L
  α*t ≤ y+t ∧ y ≤ α*t+t

theorem absent (a : ¬Often Q₀ X) : ∃ n, ∀ j, n ≤ j → ¬Q₀ j (Cyl X j) := by
  obtain ⟨n,v⟩ := not_forall.mp a
  exact ⟨n,fun j r e => v ⟨j,r,e⟩⟩

theorem usually_zero (f : Fn M) (R : N M → N M → Real M → Prop) (E : Real M → Prop)
    (β : N M) (X : Real M) : Often (supports f R E 0 β) X := by
  intro n
  refine ⟨n,refl _,?_⟩
  unfold supports Paid
  rw [←MartinLR.Grid.mul_eq,times0];exact zle _

theorem cut_band (e : Region M E) (d : Region M D) (s : Local L E) (o : Local L D)
    (p : α + γ = β + 1) (u : ¬Paid D E (S α) β L)
    (v : ¬Paid D (fun x => ¬E x) γ β L) : Band D E α β L := by
  have a : size D L = size (meet D E) L + size (meet D (fun x => ¬E x)) L := by
    apply size_add (meetR d e) (meetR d (fun x => (e x).neg)) (meetL o s)
    · exact fun _ t v => v.2 t.2
    intro x
    exact ⟨fun w => (em (E x)).imp (fun z => ⟨w,z⟩) (fun z => ⟨w,z⟩),
      fun w => w.elim And.left And.left⟩
  unfold Paid at u v
  have x := le_of_lt ((total _ _).resolve_left u)
  have y := le_of_lt ((total _ _).resolve_left v)
  rw [←MartinLR.Grid.mul_eq (S α),timesS,plus_eq,MartinLR.Grid.mul_eq] at x
  refine ⟨?_,x⟩
  apply pad _ _ _ y
  grind

theorem band_of_not_often (h : RowsAt F D f R) (e : Region M E)
    (s : ∀ j, Local (f j) E) (p : α + γ = β + 1)
    (u : ¬Often (supports f R E (S α) β) X)
    (v : ¬Often (supports f R (fun x => ¬E x) γ β) X) :
    ∃ n, ∀ j, n ≤ j → Band (R j (Cyl X j)) E α β (f j) := by
  obtain ⟨n,t⟩ := absent u
  obtain ⟨m,r⟩ := absent v
  exact ⟨plus n m,fun j l => cut_band e (chooseR (rowD h.test j) _) (s j) (h.clopen j _)
    p (t j (ll (leP _ _) l)) (r j (ll (leQ _ _) l))⟩

end Predictor

end Directed
