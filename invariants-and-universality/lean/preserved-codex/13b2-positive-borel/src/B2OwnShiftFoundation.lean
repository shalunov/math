import B2OwnShiftRelation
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


theorem wordSystem.well_founded (r : wordSystem V κ J W U N Z F)
    (o : V.Ordinal κ) (b : orderedBlock V V.omegaOne J f)
    (p : V.Rel U U R (wordPred V J Z F)) :
    InternallyWellFounded V U R := by
  by_contra bad
  obtain ⟨A,g,s,t,h⟩ := internal_descending_sequence bad
  have m : V.Map g V.omega U := ⟨t.1,fun _ a => ⟨s _ (t.2 _ a).1,(t.2 _ a).2⟩⟩
  obtain ⟨X,H,L,d,w,q⟩ := r.realize m o b
  obtain ⟨T,_,k,l⟩ := coloredRange w
  have a := (k.2 _ V.laws.infinity.1.1).1
  obtain ⟨y,v,z⟩ := V.laws.foundation T (fun e => V.laws.empty_spec _ (e ▸ a))
  obtain ⟨i,u,rfl⟩ := l _ v
  have j := V.laws.infinity.1.2 _ u
  have v₁ := (m.2 _ j).1
  have v₂ := (m.2 _ u).1
  have e := (p.2 _ _ v₁ v₂).mp (h _ u)
  exact z _ (e _ _ _ _ (wordOrdered.iff.mpr d)
    ((r.cover v₁).mpr (q _ j).1) ((r.cover v₂).mpr (q _ u).1)
    (q _ j).2 (q _ u).2) (k.2 _ j).1

end IU13B2.Dyadic.InternalTree.Loom
