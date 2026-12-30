import B2AllWindows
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
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

def treeFrom (V : ZFCModel.{0}) (π F d J γ κ A D K T : V.obj) (p : V.obj → V.obj → Prop) :=
  rankTree V π γ κ K J A D T ∧ ∃ Y Q, signedBody V π Y Q p ∧ recordedStems V F d Y Q K

theorem fourMatrix.tree {p : V.obj → V.obj → Prop} (h : fourMatrix V p)
    (e : Grid V π) (m : V.Map d F V.omega) (J γ κ A D : V.obj) :
    ∃ K T, treeFrom V π F d J γ κ A D K T p := by
  obtain ⟨Y,Q,b⟩ := h.closedBody e
  obtain ⟨K,c⟩ := recordedStems.make V m Y Q
  obtain ⟨T,t⟩ := rankTree.make V π γ κ K J A D
  exact ⟨K,T,t,Y,Q,b,c⟩

theorem treeFrom.ground {p : V.obj → V.obj → Prop} (h : treeFrom V π F d J γ κ A D K T p)
    (g : Grid V π) (w : words V F) (m : V.Map d F V.omega) (l : V.InjOn d F)
    (e : sectionArrows V F d J) (b : letterBank V γ κ A D) (s : V.sub V.omegaOne κ)
    (x y : V.obj) (rx : real V x) (ry : real V y) :
    ordinalProjection V γ T x y ↔ p x y := by
  obtain ⟨r,Y,Q,z,c⟩ := h
  exact (r.projection g b rx ry).trans (z.read w m l c e s rx ry).symm

def builtSigns (V : ZFCModel.{0}) (R κ γ T U : V.obj) :=
  signedTrees V R γ T U ∧ ∃ π F d J A D K L, Grid V π ∧ words V F ∧ V.Map d F V.omega ∧
    V.InjOn d F ∧ V.Onto d F V.omega ∧ sectionArrows V F d J ∧ letterBank V γ κ A D ∧
    treeFrom V π F d J γ κ A D K T (V.atPair R) ∧
    treeFrom V π F d J γ κ A D L U (fun x y => ¬V.atPair R x y)

theorem signedPayoff.trees (h : signedPayoff V R) (s : V.sub V.omegaOne κ) :
    ∃ γ T U, builtSigns V R κ γ T U := by
  obtain ⟨π,g⟩ := grid_exists V
  obtain ⟨F,w,d,m,l,o⟩ := number_words V
  obtain ⟨J,e⟩ := sectionArrows.make V F d
  obtain ⟨γ,A,D,a,b⟩ := letterBank.ordinal (s _ V.laws.omegaOne_spec.2.1)
  obtain ⟨K,T,t⟩ := h.matrix.tree g m J γ κ A D
  obtain ⟨L,U,u⟩ := h.opposite.tree g m J γ κ A D
  exact ⟨γ,T,U,⟨a,t.ground g w m l e b s,u.ground g w m l e b s⟩,
    π,F,d,J,A,D,K,L,g,w,m,l,o,e,b,t,u⟩

theorem originalSign.ground (h : originalSign V R) :
    ∃ γ T U, signedTrees V R γ T U := by
  obtain ⟨γ,T,U,t,_⟩ := h.signed.1.trees (κ := V.omegaOne) (fun _ r => r)
  exact ⟨γ,T,U,t⟩

end IU13B2.Dyadic.InternalTree.Loom
