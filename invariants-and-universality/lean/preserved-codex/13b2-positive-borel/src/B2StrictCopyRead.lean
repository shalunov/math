import B2StrictCopyCopied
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


variable {g₁ : V.obj}

theorem innerEmbedding.readPair (a : innerEmbedding V X B j)
    (m : V.mem f X) (n : V.mem x X) (t : V.mem y X) :
    V.atPair (V.app j f) (V.app j x) (V.app j y) ↔ V.atPair f x y :=
  (a.read (relativeTicket.atPair V 0 1 2) (push f (push x (V.env y)))
    (by rintro (_|_|i); exact m; exact n; exact t)).symm

theorem innerEmbedding.graphRead (a : innerEmbedding V X B j)
    (m : V.mem f X) (n : V.mem x X)
    (r : V.atPair (V.app j f) (V.app j x) y)
    (un : ∀ z, V.atPair (V.app j f) (V.app j x) z → z = y) :
    ∃ t, V.mem t X ∧ V.atPair f x t ∧ V.app j t = y := by
  obtain ⟨t,q⟩ := (a.read (relativeTicket.outExists V 0 1) (push f (V.env x))
    (by rintro (_|i); exact m; exact n)).mpr ⟨_,r⟩
  have l := (sharp_ambient_ordered_mem_fields a.tx (a.tx _ m _ q)).2
  exact ⟨t,l,q,un _ ((a.readPair m n l).mpr q)⟩

theorem comparedSpan.contains (d : comparedSpan V X B j K I e A T p i g₁)
    (m : V.mem f X) (n : V.mem a I) (r : V.atPair (V.app j f) (V.app e a) y)
    (un : ∀ z, V.atPair (V.app j f) (V.app e a) z → z = y) :
    V.mem y A ∧ V.atPair (V.app i f) (V.app p (V.app e a)) (V.app p y) := by
  have t := d.labels _ n
  have h := d.arrows _ m
  rw [← h,← d.read _ t] at r un
  obtain ⟨w,b,q,c⟩ := d.returnMap.graphRead (d.forward.map.2 _ m).1 (d.collapse.map.2 _ t).1 r un
  subst y
  exact ⟨(d.low.2 _ b).1,by rw [d.inverse b]; exact q⟩

end IU13B2.Dyadic.InternalTree.Loom
