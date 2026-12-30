import B2OwnShiftUnion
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


structure wordSample (V : ZFCModel.{0}) (U Z F X H x a : V.obj) : Prop where
  code : V.mem x U
  cover : wordCovered V Z x X
  read : wordRead V Z F H x a

theorem wordSystem.sample (r : wordSystem V κ J W U N Z F)
    (p : blockPlacement V X J H) (u : V.mem x U) (l : wordCovered V Z x X) :
    ∃ a, wordSample V U Z F X H x a := by
  obtain ⟨y,_,q,_⟩ := r.read u p ((r.cover u).mp l)
  exact ⟨y,u,l,q⟩

theorem wordSystem.triple (r : wordSystem V κ J W U N Z F)
    (o : V.Ordinal κ) (h : orderedBlock V V.omegaOne J f)
    (u : V.mem x U) (v : V.mem y U) (w : V.mem z U) :
    ∃ X H a b c, blockPlacement V X J H ∧ wordSample V U Z F X H x a ∧
      wordSample V U Z F X H y b ∧ wordSample V U Z F X H z c := by
  obtain ⟨_,d,k,_⟩ := r.support u
  obtain ⟨_,e,l,_⟩ := r.support v
  obtain ⟨_,g,m,_⟩ := r.support w
  obtain ⟨_,q,i,j,_⟩ := d.merge e
  obtain ⟨X,t,s,z',_⟩ := q.merge g
  obtain ⟨H,p⟩ := h.place o t.1 t.count
  obtain ⟨a,r₁⟩ := r.sample p u ((k.larger i).larger s)
  obtain ⟨b,r₂⟩ := r.sample p v ((l.larger j).larger s)
  obtain ⟨c,r₃⟩ := r.sample p w (m.larger z')
  exact ⟨X,H,a,b,c,p,r₁,r₂,r₃⟩

def wordStable (V : ZFCModel.{0}) (J U Z F : V.obj) :=
  ∀ X H x y a b, blockPlacement V X J H → wordSample V U Z F X H x a →
    wordSample V U Z F X H y b → V.mem a b → wordPred V J Z F x y

def wordSeparated (V : ZFCModel.{0}) (J U Z F : V.obj) :=
  ∀ X H x y a b, blockPlacement V X J H → wordSample V U Z F X H x a →
    wordSample V U Z F X H y b → a ≠ b →
      ∃ z c, wordSample V U Z F X H z c ∧ ¬(V.mem c a ↔ V.mem c b)

end IU13B2.Dyadic.InternalTree.Loom
