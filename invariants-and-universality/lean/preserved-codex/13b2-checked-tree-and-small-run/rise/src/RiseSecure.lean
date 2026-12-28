import RiseHandoff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}


theorem secure_step (it : Iteration V P L T D₀) (o : V.Ordinal J) (sub : V.sub J V.omegaTwo)
    (w : Span V P L A J) (ca : Retrieval V P L A) (p₀ : V.mem P A) (d₀ : V.mem D A)
    (h : Tile V P L A J i b F) (p : V.Product P P B₁) :
    ∃ j q B, V.sub B B₁ ∧ Tile V P L A J j q B ∧ MoveTo V P L J D i b F j q B ∧
      ∃ R, Cut V P j R ∧ Tracks V R L j q F := by
  obtain ⟨i₀,i₁,Q,c,m,e⟩ := h
  have a : ∃ j, V.mem j J ∧ V.mem j A ∧ V.sub i j ∧ (V.mem D J → V.sub D j) := by
    by_cases t : V.mem D J
    · rcases o.2.2 _ _ i₀ t with rfl|l|l
      · exact ⟨_,i₀,i₁,refl _,fun _ => refl _⟩
      · exact ⟨_,t,d₀,o.2.1 _ t _ l,fun _ => refl _⟩
      exact ⟨_,i₀,i₁,refl _,fun _ => o.2.1 _ i₀ _ l⟩
    exact ⟨_,i₀,i₁,refl _,fun h => (t h).elim⟩
  obtain ⟨j,j₀,j₁,l,k⟩ := a
  obtain ⟨R,r⟩ := cut_exists V P j
  obtain ⟨q,q₀,q₁,t⟩ := w i j i₀ i₁ j₀ j₁ l Q R c r b F m e
  let M := graph (cut_order it.orderOn r)
  have restr : Restricted V L R M.edges := fun _ _ => M.edge _ _
  have g : ∃ X, DenseOn V P L X ∧ V.mem X A ∧ (DenseOn V P L D → D = X) := by
    by_cases u : DenseOn V P L D
    · exact ⟨D,u,d₀,fun _ => rfl⟩
    exact ⟨P,⟨refl _,fun _ y => ⟨_,y,it.orderOn.refl _ y⟩⟩,p₀,fun v => (u v).elim⟩
  obtain ⟨X,d,z,v⟩ := g
  obtain ⟨B,sm,fr,cr,li⟩ := fresh_front it (sub _ i₀) (sub _ j₀) l c r restr p ca e q₀ q₁ t d j₁ z
  exact ⟨_,_,_,sm,⟨j₀,j₁,R,r,q₀,fr⟩,⟨l,k,q₁,cr,fun y => (v y).symm ▸ li⟩,R,r,t⟩


def Secure (V : ZFCModel.{0}) (P L J w x y : V.obj) :=
  March V P L J w x y ∧ ∃ n m i b F j q B R, Record V x n i b F ∧ Record V y m j q B ∧
    Cut V P j R ∧ Tracks V R L j q F

theorem dSecure (V : ZFCModel.{0}) (P L J w x y : Nat) :
    V.D (fun s => Secure V (s P) (s L) (s J) (s w) (s x) (s y)) := by
  unfold Secure
  apply ZFCModel.D.both
  · apply dMarch
  unfold Record Cut early support Tracks Fits Bank13B2.Prefix
  int16410

end IU13B2.Dyadic.InternalTree.Rise
