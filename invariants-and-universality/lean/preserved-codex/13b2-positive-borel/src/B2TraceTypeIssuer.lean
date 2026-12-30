import B2TraceTypeShoot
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


theorem elasticReply.issuer (r : elasticReply G a₀ X τ W A f j μ Y c Z)
    (l : Inaccessible V δ) (ed : V.mem η δ) (me : V.mem μ η)
    (ld : V.mem ℓ δ) (ml : V.mem μ ℓ) (o : V.Ordinal θ) (dt : V.mem δ θ) :
    ∃ R M₀ i, Nonempty (localMove V δ a₀.H Z μ ℓ θ R M₀ i (V.app a₀.H η)) := by
  obtain ⟨md,om,_,st⟩ := lawfulWidth.iff.mp r.law
  obtain ⟨_,_,_,_,_,_,_,_,s,_⟩ := r.marked
  have d := strong_issuers a₀.levelsOk l s md om o dt st
  obtain ⟨R,Y',j',code⟩ := d.2.2 _ ld ml
  have m := a₀.levelsOk.ordinals l.1.1 (below_top ed) _ me
  exact ⟨_,_,_,choose_local_move (issuerCode.read l a₀.levelsOk md om ml ld o dt
    (column_level a₀.levelsOk ed) ⟨_,m⟩ code) (a₀.levelsOk.trans l.1.1 (below_top ed))⟩

end IU13B2.Dyadic.InternalTree.Loom
