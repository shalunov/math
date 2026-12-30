import B2OwnRoundRoot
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


theorem roundCodes.fresh
    (s : roundCodes G a₀.H κ c Z₂ q Z₀ G₁ W₁ Z₁)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (t : entryBack a₀.emb ξ X xx yy ii ww n u v f)
    (base : playBase G δ (V.ordered X f) τ W A)
    (o : V.Ordinal α) (y : V.mem τ α) (pn : V.mem p V.omega)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) (rd : V.mem ρ δ) (kr : V.mem κ ρ) :
    ∃ e μ N, a₀.ext.mem oo e ∧ V.mem ρ μ ∧ V.mem μ δ ∧
      recordHit a₀ d (V.ordered p (V.ordered n v)) μ N e ∧
      freshRecord G a₀ d c X τ W A f n u v α μ N ∧ V.atPair N q Z₀ := by
  obtain ⟨b,bw,late⟩ := lengthRead.visible d₀ e₀ rd l.1
  obtain ⟨e,μ,N,after,hit,fr,tests⟩ :=
    t.withLower l s.entry s.lower s.returnTest d₀ base o y pn bw
  obtain ⟨gt,rμ⟩ := late _ _ hit.1 after hit.2.2.2
  have md := fr.upperWidth.1
  have km := (ord_mem l.1.1.1 md).1 _ rμ _ kr
  have sub := a₀.levelsOk.mono l.1.1.1 (below_top md) km
  exact ⟨e,μ,N,gt,rμ,md,hit,fr,tests _ (fixedMapUp sub s.lowerMap) s.lowerArgs⟩

end IU13B2.Dyadic.InternalTree.Loom
