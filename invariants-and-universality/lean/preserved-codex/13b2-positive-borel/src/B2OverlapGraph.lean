import B2OverlapNode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

structure overlapGraph (V : ZFCModel.{0}) (γ T U P J : V.obj) : Prop where
  nodes : V.Product T U P
  steps : ∀ p q, V.mem p P → V.mem q P → (V.atPair J p q ↔ overlapStep V V.omega γ p q)

theorem overlapGraph.build (V : ZFCModel.{0}) (γ T U : V.obj) :
    ∃ P J, overlapGraph V γ T U P J := by
  obtain ⟨P,m⟩ := V.cartesian T U
  obtain ⟨J,r⟩ := V.relate P P (push V.omega (V.env γ))
    (fun a => overlapStep V (a 2) (a 3) (a 0) (a 1))
    (by unfold overlapStep pairedLevel FunctionOn takeBits IU16410.Sets.sub; int16410)
  exact ⟨P,J,m,r.2⟩

theorem checked_word_pair (ι : Inclusion V N₀) {x y : N₀.obj}
    (p : ι.j z = N₀.ordered x y) :
    ∃ a b, z = V.ordered a b ∧ ι.j a = x ∧ ι.j b = y := by
  obtain ⟨_,_,_,t,c,_⟩ := Fragment.universe_above V z
  have h := Rise.trans_image ι t.transitive
  obtain ⟨r,s⟩ := Fragment.components h (p ▸ (ι.mem _ _).mpr c)
  obtain ⟨a,_,rfl⟩ := (ι.members _ _).mp r
  obtain ⟨b,_,rfl⟩ := (ι.members _ _).mp s
  exact ⟨_,_,ι.inj _ _ (p.trans (ι.ordered _ _).symm),rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
