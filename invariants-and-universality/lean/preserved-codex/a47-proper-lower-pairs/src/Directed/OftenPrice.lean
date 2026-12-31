import Directed.Crossing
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

def Supported (S₀ E : Real M → Prop) (α β : N M) :=
  ∀ b, ∃ P n, Region M P ∧ Local n P ∧ Local n E ∧ approx S₀ P b ∧ Priced P E α β n b

theorem often_price (ad : AD M) (g : MapD F) (d : Region M D)
    (h : RowsAt F D f R) (u : Region M E) (r : ∀ j, Local (f j) E)
    (s : Region M S₀) (o : Observable F D S₀)
    (w : ∀ x, S₀ x → D x ∧ Often (supports f R E α β) (F x)) :
    Supported S₀ E α β := by
  intro b
  let Q₀ := supports f R E α β
  have q : SeqDef M Q₀ := supportsD h u α β
  obtain ⟨m,P,p,y⟩ := observable_approx ad g d s o (S b)
  let n := plus m (S (S (S b)))
  have l : m ≤ n := leP _ _
  let T := earliest Q₀ P m n
  have t : SeqDef M T := earliestD q p m n
  have a := crossing_close q l w y
  have c (j) := pick_price (j:=j) h u (r j) t
    (α:=α) (β:=β) (fun _ z => z.2.1)
  let H := fun i => pick R T (plus n i)
  have v : Inside (fun i => f (plus n i)) :=
    graph_exists ((FnV.fixed h.level).call ((Num.const n).add (Num.norm (V.root M))))
  have z (i) : approx (crossing F D Q₀ P m n i) (H i) (plus (S (S (S b))) i) := by
    apply cheaper (pick_close h T (plus n i))
    exact ll (monoL _ (leQ m _)) (le_of_lt (next _))
  obtain ⟨A,L,a₁,a₂,a₃,a₄,a₅⟩ := paid_union (H₀:=H) (b₀:=S b) ad
    (crossingD g d q p m n) (crossing_disjoint _ _ _ _ l) u v
    (fun i => r _) (fun i => (c _).1) (fun i => (c _).2.1) z (fun i => (c _).2.2)
  refine ⟨A,L,a₁,a₂,a₃,a.next a₄,?_⟩
  unfold Priced at *
  rw [double_power] at a₅
  apply dropL (show 0 < (2:N M) from ltS.mpr (zle _))
  apply ll _ (ll a₅ _)
  · exact Or.inl (by grind)
  exact slack ((α+β)*pow L) (by grind)

end Predictor

end Directed
