import B2PacketConflict
import SharpActualEMSilverTrials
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

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

def failedTrials (V : ZFCModel.{0}) (A γ : V.obj) (H : V.obj → Prop) :=
  ∃ k v W Q D E S, SharpEMSearchBound V A γ k ∧ H v ∧ V.mem k v ∧
    sharpEMCutFrame V A v W Q D E S ∧
    ∀ d, V.Ordinal d → ∃ σ L Y F t X,
      SharpEMRealizationTest V A γ k v σ L Y H ∧
      V.Map F (V.succ d) t ∧ sharpEMAccum V H t ∧
      (∀ h, V.mem h (V.succ d) → V.mem v (V.app F h) ∧ sharpEMAccum V H (V.app F h) ∧
        sharpEMRealizingLevel V A γ σ σ L L (V.app F h) t X) ∧
      (∀ h l, V.mem h (V.succ d) → V.mem l (V.succ d) → V.mem h l → V.mem (V.app F h) (V.app F l)) ∧
      ∀ G : SharpEMDecoder V, sharpEMGapTrial G A γ σ L Y v W Q S H ∨
        sharpEMChangedTrial G A Y W Q E S

theorem rejectedRoot.all_trials (r : rejectedRoot V x) (c : sharpEMCodes V A x)
    (o : V.Ordinal γ) (z : V.sub A γ)
    (t : forcingTail V (sharpLiteralConstructible V A) 𝒥 (fun y => y = A) γ) :
    failedTrials V A γ 𝒥 := by
  obtain ⟨k,v,b,h,m,p⟩ := sharp_actual_em_realization_test o z t
  obtain ⟨W,Q,D,E,S,f⟩ := sharp_actual_em_cut_at A (t.ord _ h).1
  refine ⟨k,v,W,Q,D,E,S,b,h,m,f,?_⟩
  intro d l
  obtain ⟨σ,L,Y,F,t₀,X,a,j,u,w,i⟩ := p d l
  refine ⟨σ,L,Y,F,t₀,X,a,j,u,w,i,?_⟩
  intro G
  by_cases e : sharpEMGapTrial G A γ σ L Y v W Q S 𝒥
  · exact .inl e
  exact .inr <| Classical.byContradiction fun n =>
    r A c _ ((a.trials G f).2.mpr ⟨e,n⟩)

theorem rejectedRoot.witness (r : rejectedRoot V x) (t : allLiteralTails V) :
    ∃ α X R β f B T u J, Marked V α X R β f B T u x ∧
      sharpLiteralConstructible V B x ∧
      forcingTail V (sharpLiteralConstructible V B) J (fun y => y = B) β ∧
      badWitness V sharpEMTheta B ∧ failedTrials V B β J := by
  obtain ⟨α,X,R,β,f,B,T,u,J,m,s,h⟩ := t.everySet x
  have c : sharpEMCodes V B x := ⟨α,X,R,β,f,T,u,m⟩
  refine ⟨α,X,R,β,f,B,T,u,J,m,s,h,⟨t.everySet B,?_⟩,
    r.all_trials c m.addresses.ord m.bounded h⟩
  intro y z
  rcases (sharp_actual_em_theta_at _ _ _).mp z with q|q
  · exact r B c y q.2
  exact q.1 ⟨β,m.addresses.ord,m.bounded⟩

end IU13B2.Dyadic.InternalTree.Loom
