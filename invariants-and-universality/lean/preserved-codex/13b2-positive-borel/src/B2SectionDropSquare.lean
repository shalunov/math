import B2SectionDropShift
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (sr : sameLower s₁ X B b Y N e C μ ℓ η A' T' p i' g₁)
include sr in
theorem sameLower.square (l : guardLimit V X V.omega) (m : V.mem μ η) :
    V.mem ℓ s₁.B ∧ V.mem ℓ T' ∧ stageSquare V T' ℓ s₁.B := by
  have d := sr.data
  have v := l _ d.bounded d.ordinal d.guard
  obtain ⟨u,u₀,mu⟩ := v _ m
  obtain ⟨y,y₀,uy⟩ := v _ u₀
  have t := d.selected.source.trans
  have sq := d.level.square d.ordinal t d.bounded mu uy y₀
  have mc := d.level.ordinalSub d.ordinal t d.bounded _ m
  have sm := d.lower.width mc
  have s := (sr.span.forward.read (stageSquare.ticket V 0 1)
    (push μ (V.env C)) (by rintro (_|n); exact t _ d.cut _ mc; exact d.cut)).mp sq
  change stageSquare V T' (V.app i' μ) (V.app i' C) at s
  rw [sr.before _ mc,sr.image] at s
  exact ⟨sm,(sr.after _ sm).1,fun _ w e => s _ w (e.enlarge d.lower.jump)⟩

include sr in
theorem sameLower.transfer (l : guardLimit V X V.omega) (m : V.mem μ η)
    (a : stageEncoder V B) (y : V.isTrans Y) (d : stageDecoder V Y) :
    V.mem ℓ T' ∧ smallTransfer V T' ℓ Y := by
  obtain ⟨w,k,s⟩ := sr.square l m
  have t := sr.data.target
  have z : stageSquare V T' ℓ Y := fun _ u₀ q => y _ t _ (s _ u₀ q)
  have c := (sr.span.returnMap.read (stageEncoder.ticket V) (V.env ℓ) (fun _ => k)).mpr a
  exact ⟨k,z.small sr.data.lower.ordinal k (y _ t _ w) c d⟩

end IU13B2.Dyadic.InternalTree.Loom
