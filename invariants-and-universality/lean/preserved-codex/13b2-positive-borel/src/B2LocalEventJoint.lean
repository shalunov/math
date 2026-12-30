import B2LocalEventProject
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {S₀ : returnData V} {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.joint (d : ownedIndex V A S₀ a D)
    (e : ownedIndex V A S₀ b C) :
    ∃ s B u v, ownedIndex V A S₀ s B ∧ V.mem u A ∧ V.mem v A ∧
      fiberChange V S₀.f s a B D u ∧ fiberChange V S₀.f s b B C v := by
  obtain ⟨s,r,t,l,r₁,t₁,r₂,t₂⟩ := q₀.projections d.label e.label
  obtain ⟨B,h,y,z⟩ := q₀.cutBoth r₁ t₁ d.dom e.dom
  have rule : relativeTicket V (fun _ q => ∀ x, V.mem x (q 0) →
      cutsTo V (q 1) (q 2) x → cutsTo V (q 3) (q 4) x → V.mem x (q 5)) := by
    repeat' first | apply cutsTo.ticket | apply relativeTicket.mem |
      apply relativeTicket.inside | apply relativeTicket.imp
  have w := q₀.inner.read rule
    (push S₀.K (push r (push D (push t (push C (V.env B)))))) (by
      rintro (_|_|_|_|_|n)
      · exact q₀.bridge.core.domain
      · exact r₁
      · exact d.dom
      · exact t₁
      · exact e.dom
      exact h)
  have hit := w.mp (fun _ g i j => (z _ g).mpr ⟨i,j⟩)
    s (q₀.bridge.core.cover _ l) ⟨_,d.hit,r₂⟩ ⟨_,e.hit,t₂⟩
  have k' : ownedIndex V A S₀ s B := ⟨⟨l,y,hit⟩,h⟩
  obtain ⟨u,x,f⟩ := q₀.cutProject r₁ k' d r₂ (fun _ m => ((z _ (y _ m)).mp m).1)
  obtain ⟨v,p,g⟩ := q₀.cutProject t₁ k' e t₂ (fun _ m => ((z _ (y _ m)).mp m).2)
  exact ⟨_,_,_,_,k',x,p,f,g⟩

end IU13B2.Dyadic.InternalTree.Loom
