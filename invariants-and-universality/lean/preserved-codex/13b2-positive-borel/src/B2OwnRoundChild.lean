import B2OwnRoundSave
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}

variable {X₂ W₂ T₂ E₂ f₂ j₂ k₃ f₃ μ₃ Y₃ w₃ : V.obj}
variable {Y₄ μ₄ k₄ B₄ f₄ ℓ₄ : V.obj}

theorem roundData.child (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ)
    (prior : heldReply V D T δ a₀.H κ ρ L j₁ W₁ Z₁ θ X j f₁ μ Y ℓ)
    (gt : V.mem θ ν) (nd : V.mem ν δ)
    (pr : proposedWord V T (readKit G) c m₂ ν p₂ k₂ n₂ u₂ v₂ N₂)
    (old : V.atPair (V.app i L) (V.ordered Z' (V.ordered μ Y)) α)
    (fw : V.sub Z' R') (tag : V.atPair (V.app i K) (V.ordered R' m₂) α)
    (rise : V.mem μ ν) (test : V.atPair N₂ q Z₀) :
    ∃ w B f k f₂ w₃ μ₃ Y₃ X₂ E₂ k₃,
      V.mem θ w ∧ V.mem ν w ∧ V.mem w w₃ ∧ V.mem (V.app E₂ ν) δ ∧
      widthStep V X T B f w (fun η => V.mem η ℓ) ∧
      widthStep V T B X₂ E₂ w₃ (fun η => V.mem η w) ∧
      storedCut V D X₂ k₃ δ a₀.H κ ρ ∧
      (∀ x, V.mem x D → V.app k x = V.app f (V.app j x)) ∧
      (∀ x, V.mem x D → V.app k₃ x = V.app E₂ (V.app i x)) ∧
      V.sub (V.app f f₁) f₂ ∧
      oddWord V B (V.app k X₁) (V.app k ξ) (V.app k K) (V.app k j₁) m₂ k₂ u₂ v₂ f₂ ∧
      V.atPair (V.app k₃ Q) (V.app E₂ m₂) (V.ordered μ₃ Y₃) ∧
      heldReply V D X₂ δ a₀.H κ ρ L j₁ W₁ Z₁ (V.app E₂ ν) B k f₂ μ₃ Y₃ w₃ ∧
      savesReplies V D T X₂ δ a₀.H κ ρ L j₁ W₁ Z₁ θ E₂ ν := by
  have o := a.large.1.1.1
  obtain ⟨w,B,f,k,f₂,w₃,μ₃,Y₃,X₂,E₂,k₃,_,tw,nw,wm,mw,wd',hw,hw',go,back,_,join₂,
    odd,even,eq₁,eq₂,sub,written,saved,legal,fix,jump,cover⟩ :=
    a.nonemptyRound p prior.odd prior.same prior.large prior.below (o.1 _ nd _ gt)
      prior.line prior.low pr old fw tag rise test
  have ww := hw'.1.1.1 _ mw _ wm
  have rn := (ord_mem o nd).1 _ rise _ prior.low
  have nm := (ord_mem hw'.1.1 mw).1 _ wm _ nw
  have dt : V.mem δ T := p.path.fixed ▸ (p.path.arrow.1.2 _ p.path.height).1
  have jd := (back.keepsBySpan a.large.1 a₀.levelsOk wd' dt).2 _ nd
  exact ⟨w,B,f,k,f₂,w₃,μ₃,Y₃,X₂,E₂,k₃,tw,nw,ww,jd,go,back,even,eq₁,eq₂,sub,written,legal,
    a.save p even odd gt rn nm mw wd' hw' saved back.arrow join₂ fix jump
      (fun C β r h => cover C β r (hw.1.1.1 _ nw _ h)) legal⟩

end IU13B2.Dyadic.InternalTree.Loom
