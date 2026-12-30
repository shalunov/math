import B2OwnShiftSampling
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


theorem wordStable.at_sample (w : wordStable V J U Z F)
    (p : V.Rel U U R (wordPred V J Z F)) (s : blockPlacement V X J H)
    (u : wordSample V U Z F X H x a) (v : wordSample V U Z F X H y b) :
    V.atPair R x y ↔ V.mem a b := by
  rw [p.2 _ _ u.code v.code]
  exact ⟨fun z => z _ _ _ _ (wordOrdered.iff.mpr s) u.cover v.cover u.read v.read,
    w _ _ _ _ _ _ s u v⟩

theorem wordStable.twin (w : wordStable V J U Z F) (q : wordSeparated V J U Z F)
    (p : V.Rel U U R (wordPred V J Z F)) (s : blockPlacement V X J H)
    (u : wordSample V U Z F X H x a) (v : wordSample V U Z F X H y b)
    (e : wordTwin V U R x y) : a = b := by
  by_contra d
  obtain ⟨z,c,t,l⟩ := q _ _ _ _ _ _ s u v d
  exact l ((w.at_sample p s t u).symm.trans ((e _ t.code).trans (w.at_sample p s t v)))

theorem wordSystem.congruent (r : wordSystem V κ J W U N Z F)
    (o : V.Ordinal κ) (h : orderedBlock V V.omegaOne J f)
    (w : wordStable V J U Z F) (q : wordSeparated V J U Z F)
    (p : V.Rel U U R (wordPred V J Z F)) : wordCongruence V U R := by
  intro x y u v e z t
  obtain ⟨_,_,_,_,_,s,a,b,c⟩ := r.triple o h u v t
  rw [w.at_sample p s a c,w.at_sample p s b c,w.twin q p s a b e]

end IU13B2.Dyadic.InternalTree.Loom
