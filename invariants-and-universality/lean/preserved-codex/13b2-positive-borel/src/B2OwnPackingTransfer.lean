import B2OwnPackingEncode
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


def termCorrect (V : ZFCModel.{0}) (κ J U Z F π B C : V.obj) (φ : Formula) :=
  ∀ X H t s, blockPlacement V X J H → wordContext V κ Z t → termReading V U Z F X H t s →
    (sharpClassSat V.mem (fun i => V.mem i B) s φ ↔
      sharpClassSat V.mem (fun i => V.mem i C) (fun n => V.app π (t n)) φ)

theorem termCorrect.forall_ {C : V.obj} {φ : Formula} (e : termCorrect V κ J U Z F π B C φ)
    (r : wordStretch V κ J W U N Z F A T π) (l : wordSlice V J U Z F T π B C)
    (op : actsOnWords V κ W A Q) (v : wordPairer V Q)
    (k : actsOnWords V κ W A R) (d : packedWitness V B R φ) :
    termCorrect V κ J U Z F π B C (.all φ) := by
  intro X H t s p c u
  have h (n) := (u n).code
  obtain ⟨z,w,b⟩ := r.towordBook.pick op v h k d
  have step {x a X H : V.obj} {s : Nat → V.obj} (p : blockPlacement V X J H)
      (u : termReading V U Z F X H t s) (y : wordSample V U Z F X H x a) :
      sharpClassSat V.mem (fun i => V.mem i B) (push a s) φ ↔
      sharpClassSat V.mem (fun i => V.mem i C) (push (V.app π x) (fun n => V.app π (t n))) φ := by
    have eq : (fun n => V.app π (push x t n)) =
        push (V.app π x) (fun n => V.app π (t n)) := by funext n; cases n <;> rfl
    rw [← eq]
    exact e _ _ _ _ p (c.add r.towordSystem y.code) (u.cons y)
  obtain ⟨_,g,m,a⟩ := b _ _ _ p u
  constructor
  · intro old y i
    obtain ⟨x,q,rfl⟩ := r.onto _ (l.1 _ i)
    have f := c.add r.towordSystem q
    have h' : ∀ n, V.mem (push x t n) U := by rintro (_|n); exact q; exact h n
    obtain ⟨_,_,s',p',u'⟩ := r.place f h'
    have new : termReading V U Z F _ _ t (fun n => s' (n+1)) := fun n => u' (n+1)
    obtain ⟨_,g',_,a'⟩ := b _ _ _ p' new
    have ih := (step p' new g').mpr ((step p u g).mp (old _ m))
    have j : wordSample V U Z F _ _ x (s' 0) := u' 0
    exact (step p' new j).mp ((a' ih) _ ((l.2 _ _ _ _ p' j).mp i))
  intro new
  exact a ((step p u g).mpr (new _ ((l.2 _ _ _ _ p g).mpr m)))

end IU13B2.Dyadic.InternalTree.Loom
