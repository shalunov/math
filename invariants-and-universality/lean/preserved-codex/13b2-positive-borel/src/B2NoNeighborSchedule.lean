import B2NoSchedulePair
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

/-- No assignment of labels satisfying issuerNeighbors exists for
    an original diagram with a forward strict relation. Only the first
    two steps and their immediate retained predecessors are used. -/
theorem noIssuerNeighbors (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j) :
    ¬ issuerNeighbors V L I J B D P T Z := by
  intro h
  obtain ⟨u,_,_,first⟩ := h.next _ h.first
  obtain ⟨v,_,_,second⟩ := h.next _ first.toStage
  have uv := second.advances
  have nz : v ≠ V.empty := fun eq => V.laws.empty_spec _ (eq ▸ fw _ _ uv)
  obtain ⟨j,q,b,z,cl',prev,_⟩ := h.pred _ second.toStage nz
  have uj := prev _ first.toStage uv
  have jn : j ≠ V.empty := by
    intro eq
    rcases uj with same|before
    · have e := fw _ _ first.advances
      rw [same,eq] at e
      exact V.laws.empty_spec _ e
    exact V.laws.empty_spec _ (eq ▸ fw _ _ before)
  obtain ⟨i,f,a,w,cl,_,target,sq⟩ := h.pred _ z.fromStage jn
  have left : V.sub a.ℓ b.κ := by rw [← w.length]; exact z.left
  have iw := h.times _ w.fromStage
  have jw := h.times _ w.toStage
  have fm := (orig.admissible _ _ _ iw jw (.inr w.advances) w.short).1
  rw [z.label] at target sq
  exact a.noSchedulePair b (orig.ranks _ iw) (orig.ranks _ jw) fm cl cl' left ⟨target,sq⟩


end IU13B2.Dyadic.InternalTree.Loom
