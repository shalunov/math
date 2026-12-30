import B2OwnMenuSmall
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}


theorem roundData.starts (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ)
    (h : letterMenu G a₀ c q Z₀ ρ K L j₁ S₁ S₂) (b : V.mem S₁ D) :
    startRule V T V.empty δ (V.app i ρ) (V.app i K) (V.app i j₁) q Z₀ (V.app i S₁) := by
  obtain ⟨_,_,_,_,qd,qf,zd,zf,ed,ef⟩ := a.codes.kept p
  have v := p.path
  have rd := v.source _ v.height _ p.small
  have w : startRule V T (V.app i V.empty) (V.app i δ) (V.app i ρ) (V.app i K)
      (V.app i j₁) (V.app i q) (V.app i Z₀) (V.app i S₁) :=
    ((innerEmbedding.ofFull v.arrow v.source v.target).read (startRule.ticket V)
      (push V.empty (push δ (push ρ (push K (push j₁ (push q (push Z₀ (push S₁ (V.env S₁)))))))))
      (by rintro (_|_|_|_|_|_|_|_|n); exact ed; exact v.height; exact rd; exact a.tags; exact a.j; exact qd; exact zd; exact b; exact b)).mp
      (h.start v.source a.tags)
  rwa [ef,v.fixed,qf,zf] at w

theorem roundData.options (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ)
    (h : letterMenu G a₀ c q Z₀ ρ K L j₁ S₁ S₂) (b : V.mem S₂ D) :
    optionRule V T (readKit G) δ (V.app i ρ) (V.app i K) (V.app i L) c q Z₀ (V.app i S₂) := by
  obtain ⟨kit,s,cd,cf,qd,qf,zd,zf,_⟩ := a.codes.kept p
  have v := p.path
  have rd := v.source _ v.height _ p.small
  have w : optionRule V T (V.app i ∘ readKit G) (V.app i δ) (V.app i ρ) (V.app i K)
      (V.app i L) (V.app i c) (V.app i q) (V.app i Z₀) (V.app i S₂) :=
    ((innerEmbedding.ofFull v.arrow v.source v.target).read (optionRule.ticket V)
      (push δ (push ρ (push K (push L (push c (push q (push Z₀ (push S₂ (readKit G)))))))))
      (by rintro (_|_|_|_|_|_|_|_|n); exact v.height; exact rd; exact a.tags; exact a.rows; exact cd; exact qd; exact zd; exact b; exact kit n)).mp
      (h.options v.root v.source a.tags a.rows)
  rwa [s,v.fixed,cf,qf,zf] at w

end IU13B2.Dyadic.InternalTree.Loom
