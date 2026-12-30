import B2TupleRegion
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

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

theorem comparisonPacket.region_iff [Countable V.obj]
    (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (a : silverHolds V (silverEvery sharpEMTheta)) (g : Generic O S) :
    secondChallenge M γ T U d e K L B X 𝒥 S ↔ regionFailure M γ T U d e K L X S := by
  refine ⟨fun u => (c.forked a u).region,?_⟩
  rintro ⟨p,m,b,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z,_⟩
  apply (c.at_zero g).mp
  refine ⟨g.name b,?_⟩
  rw [←forcedEmpty M g]
  exact (forcesGap.truth c.trees.1 M g).mpr ⟨p,m,z⟩

theorem originalSign.levy_cases [Countable V.obj] (r : originalSign V R)
    (h' : silverHolds V (silverEvery sharpEMTheta)) (a : actualAlphabet V δ) :
    let M := levyPresentation V δ
    let E := extension M a.gen
    let i := checkInclusion M a.gen
    ∃ γ T U d e K L B β X Z 𝒥 π κ ξ P Q b b',
      comparisonPacket M R γ T U d e K L B β X Z 𝒥 ∧
      axisPacket M R π κ γ ξ T U P Q ∧ dropped V b ∧ dropped E b' ∧
      (exactProjections V E R ξ P Q (i.j ξ) (i.j P) (i.j Q) ↔
        ¬ regionFailure M γ T U d e K L X a.filter) ∧
      ∀ tasks : Set (copyRequest V),
        pairedArenas V E tasks b ξ P Q (i.j (V.app a.H δ)) a.F b' (i.j ξ) (i.j P) (i.j Q) →
        (∀ j ∈ tasks, properDiagram j) →
        won V R ∨
          rejectedPlay i tasks ξ P (fun _ y => y) (fun x _ => V.app b x) ∨
          rejectedPlay i tasks ξ Q (fun x _ => x) (fun _ y => y) ∨
          (collision i ξ P Q ∧ regionFailure M γ T U d e K L X a.filter) := by
  intro M E i
  obtain ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,π,κ,ξ,P,Q,b,b',c,u,v,w,p⟩ := r.retained_game h' a
  have eq := c.region_iff h' a.gen
  refine ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,π,κ,ξ,P,Q,b,b',c,u,v,w,
    (u.exact a.gen).trans (not_congr ((c.at_zero a.gen).trans eq)),?_⟩
  intro t z l
  rcases p t z l with s|s|⟨k,y⟩
  · exact .inl s
  · exact s.rejected.elim (fun i => .inr (.inl i)) (fun j => .inr (.inr (.inl j)))
  exact .inr (.inr (.inr ⟨k,eq.mp ((c.marked_iff h').mpr y)⟩))


end IU13B2.Dyadic.InternalTree.Loom
