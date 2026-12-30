import B2IndeliblePair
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

def splittingChallenge (M : Presentation O) (γ T U π d K L B X Z : V.obj)
    (J : V.obj → Prop) (S : Set V.obj) :=
  ∃ p ∈ S, V.mem p Z ∧ ∃ a b, V.mem a X ∧ V.mem b X ∧ forcesGap M γ T U a b p ∧
    (∀ {S' : Set V.obj} (g' : Generic O S'), p ∈ S' →
      sameChallenge M γ T U π d K L B X a b J g') ∧
    ∀ q ∈ S, IU11121.Forcing.Refines O q p →
      ∃ r s, s ∈ S ∧ V.mem r Z ∧ V.mem s Z ∧ forcesGap M γ T U a b r ∧
        forcesGap M γ T U a b s ∧ (bitFork M q a r s ∨ bitFork M q b r s) ∧
        ¬∃ t, IU11121.Forcing.Refines O t r ∧ IU11121.Forcing.Refines O t s

theorem comparisonPacket.splits (u : comparisonPacket M R γ T U π d K L B β X Z 𝒥)
    (g : Generic O S) :
    (∃ x y, freshGap (checkInclusion M g) γ T U x y) ↔
      splittingChallenge M γ T U π d K L B X Z 𝒥 S := by
  rw [u.zone.met u.trees.1 u.pre.1 g]
  refine ⟨?_,fun ⟨p,k,m,_⟩ => ⟨p,k,m⟩⟩
  rintro ⟨p,k,m⟩
  obtain ⟨a,b,c,d₀,f⟩ := (u.zone _).mp m
  refine ⟨p,k,m,a,b,c,d₀,f,fun {_} g' w => u.challenge f g' w,?_⟩
  intro q w e
  have t := u.zone.down m e
  have v := f.down e
  obtain ⟨r,s,l,y⟩ := v.fork u.trees.1 g w
  have j := y.elim (fun x => x.1) (fun x => x.1)
  have i := y.elim (fun x => x.2.1) (fun x => x.2.1)
  exact ⟨r,s,l,u.zone.down t j,u.zone.down t i,v.down j,v.down i,y,
    y.elim (fun x => x.separate) (fun x => x.separate)⟩

theorem comparisonPacket.game (u : comparisonPacket M R γ T U π d K L B β X Z 𝒥)
    (g : Generic O S) {tasks : Set (copyRequest V)} {D' F' e' : (extension M g).obj}
    (h : pairedArenas V (extension M g) tasks e γ T U D' F' e' (check M g γ)
      (check M g T) (check M g U))
    (m : moveAlphabet (extension M g) D' F') (q : dropped V e) (q' : dropped (extension M g) e')
    (l : ∀ j ∈ tasks, properDiagram j) :
    won V R ∨ rankObjection V tasks e γ T U ∨
      (collision (checkInclusion M g) γ T U ∧ splittingChallenge M γ T U π d K L B X Z 𝒥 S) := by
  rcases h.rank_test (ι := checkInclusion M g) u.trees.1 m q q' l with p|p|p
  · exact .inl p
  · exact .inr (.inl p)
  refine .inr (.inr ⟨p,(u.splits g).mp ?_⟩)
  obtain ⟨_,_,x,y,_,_,_,_,_,_,b⟩ := p
  exact ⟨x,y,b⟩

end IU13B2.Dyadic.InternalTree.Loom
