import B2OwnPackingFiber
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


theorem wordSlice.transitive {C : V.obj} (l : wordSlice V J U Z F T π B C)
    (r : wordStretch V κ J W U N Z F A T π) (w : V.isTrans B) : V.isTrans C := by
  intro x i y j
  have k := l.1 _ i
  obtain ⟨a,u,e⟩ := r.onto _ k
  obtain ⟨b,v,g⟩ := r.onto _ (r.tr _ k _ j)
  rw [← e] at i j
  rw [← g] at j ⊢
  obtain ⟨_,h⟩ := r.block
  obtain ⟨_,_,_,_,_,p,q,t,_⟩ := r.towordSystem.triple r.ord h u v v
  exact (l.2 _ _ _ _ p t).mpr
    (w _ ((l.2 _ _ _ _ p q).mp i) _ ((r.edge _ _ _ _ _ _ p t q).mp j))

def wordContext (V : ZFCModel.{0}) (κ Z : V.obj) (t : Nat → V.obj) :=
  ∃ X, wordSupport V κ X ∧ ∀ n, wordCovered V Z (t n) X

def termReading (V : ZFCModel.{0}) (U Z F X H : V.obj) (t s : Nat → V.obj) :=
  ∀ n, wordSample V U Z F X H (t n) (s n)

theorem wordContext.add (c : wordContext V κ Z t) (r : wordSystem V κ J W U N Z F)
    (u : V.mem x U) : wordContext V κ Z (push x t) := by
  obtain ⟨_,h,k⟩ := c
  obtain ⟨_,p,q,_⟩ := r.support u
  obtain ⟨_,w,y,z,_⟩ := h.merge p
  refine ⟨_,w,?_⟩
  rintro (_|n)
  · exact q.larger z
  exact (k n).larger y

theorem wordStretch.place (r : wordStretch V κ J W U N Z F A T π)
    (c : wordContext V κ Z t) (a : ∀ n, V.mem (t n) U) :
    ∃ X H s, blockPlacement V X J H ∧ termReading V U Z F X H t s := by
  obtain ⟨_,h,k⟩ := c
  obtain ⟨_,d⟩ := r.block
  obtain ⟨_,p⟩ := d.place r.ord h.1 h.count
  choose s b using fun n => r.towordSystem.sample p (a n) (k n)
  exact ⟨_,_,s,p,b⟩

end IU13B2.Dyadic.InternalTree.Loom
