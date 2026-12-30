import B2NoIssuerPick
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

variable (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B V.omega) (root : N₀.Map π₀ (ι.j (V.app L V.empty)) Q₀)
    (ib : V.mem i B)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (cov : seesInterval ι (V.app L i) (V.app D i) s₀)

include orig tr lm fw sub root ib pos cov in
theorem scheduledIssuer.noChild {a : issuedEdge V (V.app L i) (V.app L j) f}
    (z : issuedEdge V (V.app L j) (V.app L k) q)
    (h : scheduledIssuer ι L I J B D i j f r π₀ Q₀ a)
    (cl : seedClosed V a.κ (V.app L i))
    (gap : V.mem a.ℓ z.κ) :
    ¬ ∃ w, scheduledIssuer ι L I J B D j k q w π₀ Q₀ z := by
  rintro ⟨w,y⟩
  have iw := sub _ ib
  have jw := sub _ h.keep
  have fm := (orig.admissible _ _ _ iw jw (.inr h.forward) h.arrow).1
  exact a.noSeparated z (orig.ranks _ iw) (orig.ranks _ jw) fm cl gap y.source
    (h.square orig tr lm fw sub root ib pos cov y)

include orig tr lm fw sub root ib pos cov in
theorem scheduledIssuer.noClosedChild {a : issuedEdge V (V.app L i) (V.app L j) f}
    (z : issuedEdge V (V.app L j) (V.app L k) q)
    (h : scheduledIssuer ι L I J B D i j f r π₀ Q₀ a)
    (cl : seedClosed V a.κ (V.app L i))
    (cl' : seedClosed V z.κ (V.app L j))
    (gap : V.sub a.ℓ z.κ) :
    ¬ ∃ w, scheduledIssuer ι L I J B D j k q w π₀ Q₀ z := by
  rintro ⟨w,y⟩
  have iw := sub _ ib
  have jw := sub _ h.keep
  have fm := (orig.admissible _ _ _ iw jw (.inr h.forward) h.arrow).1
  exact a.noSchedulePair z (orig.ranks _ iw) (orig.ranks _ jw) fm cl cl' gap
    (h.square orig tr lm fw sub root ib pos cov y)

end IU13B2.Dyadic.InternalTree.Loom
