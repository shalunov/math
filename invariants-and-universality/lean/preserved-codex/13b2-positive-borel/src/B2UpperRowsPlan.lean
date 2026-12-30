import B2UpperRowsRoom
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


variable {F₁ O₁ : V.obj}
theorem axisPacket.amplePlan (p₀ : axisPacket (levyPresentation V δ) R π κ γ ξ T U P Q)
    (a : actualAlphabet V δ) (w : Woodin V δ)
    (p : openPlan V O₁ T' E z G₁ K F₁ A f) :
    ∃ χ H K₀ Y η, axisHeights V δ ξ χ H K₀ Y η ∧
      planIn V (V.app H χ) O₁ T' E z G₁ K F₁ A f ∧ V.mem K η ∧
      ampleCarrier V δ a.H (V.app H χ) := by
  obtain ⟨χ,H,K₀,Y,η,h,t,e⟩ := p₀.forPlan a w p
  obtain ⟨_,ρ,k,_,_,r,q⟩ := fixedRegularBoundary h.size.1.1 h.size.2
  have d := Fragment.regular k r
  obtain ⟨ξ₀,g,l⟩ := scaleLadder.build h.size.1.1 h.size.2 d (d.1.1.1 _ q _ h.size.2)
  obtain ⟨W,v⟩ := levels.exists_of_ordinal l.height
  have o := h.size.1.1.1
  have dc := o _ (o _ (o _ h.high _ h.room.lower) _ h.target) _ h.lower
  have i := l.contains v h.levelsOk l.high
  have u := l.height.1 _ l.high
  exact ⟨_,_,_,_,_,⟨w,h.lower,h.target,h.room,u _ h.high,⟨l.card,u _ h.size.2⟩,v,l.bounded,l.closed⟩,
    ⟨p,i _ t.positions,i _ t.turns,i _ t.edges,i _ t.region,i _ t.bound,i _ t.ranks,
      i _ t.domain,i _ t.policy⟩,e,l.ample v w.1 a.levelsOk (d.1.1.1 _ q _ dc) (u _ dc)⟩

end IU13B2.Dyadic.InternalTree.Loom
