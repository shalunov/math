import B2OwnShiftList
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


def wordOrdered (V : ZFCModel.{0}) (X J H : V.obj) :=
  V.Map H X J ∧ ∀ x y a b, V.atPair H x a → V.atPair H y b → V.mem x y → V.mem a b

def wordCovered (V : ZFCModel.{0}) (Z x X : V.obj) :=
  ∀ z, V.atPair Z x z → ∀ i y, V.atPair z i y → V.mem y X

theorem wordOrdered.iff : wordOrdered V X J H ↔ blockPlacement V X J H := by
  constructor
  · rintro ⟨m,o⟩
    exact ⟨m,fun _ _ a b => o _ _ _ _ (m.2 _ a).2 (m.2 _ b).2⟩
  intro p
  refine ⟨p.map,?_⟩
  intro x y a b d e
  rw [← map_at p.map d,← map_at p.map e]
  exact p.order _ _ (pair_domain p.map d).1 (pair_domain p.map e).1

theorem wordSystem.cover (r : wordSystem V κ J W U N Z F) (u : V.mem x U) :
    wordCovered V Z x X ↔ risingTuple V (V.app N x) X (V.app Z x) := by
  obtain ⟨_,m⟩ := r.supports
  have v := r.valid _ u
  constructor
  · intro a
    exact ⟨⟨v.1.1,fun _ b => ⟨a _ (m.2 _ u).2 _ _ (v.1.2 _ b).2,(v.1.2 _ b).2⟩⟩,v.2⟩
  intro z t l i y w
  rw [← map_at m l] at w
  exact (pair_domain z.1 w).2

def wordPred (V : ZFCModel.{0}) (J Z F x y : V.obj) :=
  ∀ X H a b, wordOrdered V X J H → wordCovered V Z x X → wordCovered V Z y X →
    wordRead V Z F H x a → wordRead V Z F H y b → V.mem a b

theorem wordPred.build (V : ZFCModel.{0}) (J Z F U : V.obj) :
    ∃ R, V.Rel U U R (wordPred V J Z F) :=
  V.relate U U (push J (push Z (V.env F))) (fun s => wordPred V (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold wordPred wordOrdered wordCovered wordRead shortComposite; sets16410)

end IU13B2.Dyadic.InternalTree.Loom
