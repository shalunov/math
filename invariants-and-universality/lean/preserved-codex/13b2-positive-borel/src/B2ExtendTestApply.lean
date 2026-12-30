import B2ExtendTestConnect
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


theorem testContext.extendsOne (c : testContext V m X Y P Q H)
    (o : V.sub n m) (s : codes V n X U) (t : codes V n Y W)
    (d : pairedRelation V n X Y U W D E) (l : V.mem a m) (z : ¬V.mem a n)
    (nw : V.mem n V.omega)
    (b : ∀ k, V.mem k n → rowAssertion V P Q H (lookupEntry V a k) (lookupEntry V a k)) :
    rowAssertion V P Q H (fun r => Loom.extendsOne V D (V.app r a))
      (fun r => Loom.extendsOne V E (V.app r a)) := by
  obtain ⟨F,G,f,g,h⟩ := d.front o s t c.left c.right
  have r : rowAssertion V P Q H (fun x => V.mem x F) (fun x => V.mem x G) :=
    ⟨_,_,h H c.algebra,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨B,C,i,p,q⟩ := c.and r (c.matching l nw b)
  exact (c.release i o nw).congr (fun _ v => f.release o s c.left l z p v)
    (fun _ v => g.release o t c.right l z q v)

end IU13B2.Dyadic.InternalTree.Loom
