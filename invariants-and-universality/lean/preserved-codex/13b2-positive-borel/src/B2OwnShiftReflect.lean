import B2OwnShiftAction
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


def distinguishes (V : ZFCModel.{0}) (D : V.obj) :=
  ∀ a b c, V.atPair D (V.ordered a b) c → a ≠ b → ¬(V.mem c a ↔ V.mem c b)

theorem wordBook.same (r : wordBook V κ J W U N Z F A)
    (w : wordStable V J U Z F) (p : V.Rel U U R (wordPred V J Z F))
    (q : actsOnWords V κ W A D) (k : distinguishes V D)
    (s : blockPlacement V X J H) (u : wordSample V U Z F X H x a)
    (v : wordSample V U Z F X H y a)
    (s' : blockPlacement V Y J L) (u' : wordSample V U Z F Y L x b)
    (v' : wordSample V U Z F Y L y c) : b = c := by
  obtain ⟨z,l,m,t⟩ := r.operator q u.code v.code
  obtain ⟨_,i⟩ := r.towordSystem.sample s l (m _ u.cover v.cover)
  obtain ⟨_,j⟩ := r.towordSystem.sample s' l (m _ u'.cover v'.cover)
  by_contra n
  apply k _ _ _ (t _ _ _ _ _ s' u' v' j) n
  exact (w.at_sample p s' j u').symm.trans ((w.at_sample p s i u).trans
    ((w.at_sample p s i v).symm.trans (w.at_sample p s' j v')))

theorem wordBook.reflect (r : wordBook V κ J W U N Z F A)
    (h : orderedBlock V V.omegaOne J f)
    (w : wordStable V J U Z F) (p : V.Rel U U R (wordPred V J Z F))
    (q : actsOnWords V κ W A D) (k : distinguishes V D)
    (g : wordCollapse V U R T π) (s : blockPlacement V X J H)
    (u : wordSample V U Z F X H x a) (v : wordSample V U Z F X H y b) :
    V.app π x = V.app π y ↔ a = b := by
  have l := r.separated q k
  rw [g.equality (r.towordSystem.congruent r.ord h w l p) u.code v.code]
  refine ⟨w.twin l p s u v,?_⟩
  rintro rfl z m
  obtain ⟨_,_,_,_,_,t,u',v',j⟩ := r.towordSystem.triple r.ord h u.code v.code m
  rw [w.at_sample p t j u',w.at_sample p t j v',r.same w p q k s u v t u' v']

end IU13B2.Dyadic.InternalTree.Loom
