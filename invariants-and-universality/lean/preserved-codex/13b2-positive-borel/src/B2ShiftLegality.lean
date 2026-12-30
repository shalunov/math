import B2ShiftCharts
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

variable {m' μ' N' : V.obj}

/-- Keep the actual legal mounts on A and a.T. Make a second use of
    the higher extender on A and copy the lower one to that model.
    No equation between the original long targets is involved. -/
theorem shiftMount.separate
    {a : localMove V δ a₀.H Z κ ℓ θ R Y j (V.app a₀.H η)}
    {s : localMove V δ a₀.H Z' κ' ℓ' θ' R' Y' σ a.T}
    (p : shiftMount a₀ Q m κ μ N Z θ (V.app a₀.H η) ℓ R Y j F a)
    (q : shiftMount a₀ Q m' κ' μ' N' Z' θ' a.T ℓ' R' Y' σ F' s)
    (big : Inaccessible V η) (ed : V.mem η δ) (ke : V.mem κ' η) (lk : V.mem ℓ κ') :
    ∃ w : localMove V δ a₀.H Z' κ' ℓ' θ' R' Y' σ (V.app a₀.H η),
    ∃ b : localMove V δ a₀.H Z κ ℓ θ R Y j w.T,
    ∃ τ, shiftMount a₀ Q m' κ' μ' N' Z' θ' (V.app a₀.H η) ℓ' R' Y' σ F' w ∧
      shiftMount a₀ Q m κ μ N Z θ w.T ℓ R Y j F b ∧
      highCopy a w b τ := by
  have k := a.issuer.v.ordinals a.issuer.h.1.1 (below_top ed) _ ke
  obtain ⟨w,wp⟩ := q.rebase a.issuer.ax a.before k
  have kk := (ord_mem s.issuer.h.1.1 s.issuer.kδ).1 _ lk _ a.issuer.kell
  have kb := (w.step.1.2 _ p.source).1
  rw [(w.jumps k).1 _ kk] at kb
  obtain ⟨b,bp⟩ := p.rebase w.small w.after kb
  obtain ⟨τ,t⟩ := a.copyHigh w b big ed ke lk
  exact ⟨w,b,τ,wp,bp,t⟩

end IU13B2.Dyadic.InternalTree.Loom
