import B2OwnIndexCut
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


theorem shiftClosed.disjoint (u : shiftClosed V j) (o : V.Ordinal j)
    (d : V.mem i j) (t : V.mem a j) (v : shiftGraph V i a y f) (w : shiftGraph V j b y F) :
    False := by
  obtain ⟨z,e,_,l⟩ := u _ d _ t
  exact w.above ((v.unique l (ord_mem o t)).symm ▸ e)

theorem shiftClosed.recover (o : V.Ordinal κ) (d : V.mem α κ)
    (r : V.mem i κ) (s : V.mem j κ) (h : shiftClosed V i) (k : shiftClosed V j)
    (v : V.mem α i) (w : V.mem α j) (t : V.mem a α) (l : V.mem b α)
    (x : shiftGraph V i a y f) (z : shiftGraph V j b y F) : i = j ∧ a = b := by
  have hi := ord_mem o r
  have hj := ord_mem o s
  have eq : i = j := by
    rcases o.2.2 _ _ r s with e|e|e
    · exact e
    · exact (k.disjoint hj e (hj.1 _ w _ t) x z).elim
    exact (h.disjoint hi e (hi.1 _ v _ l) z x).elim
  subst j
  refine ⟨rfl,?_⟩
  have p := ord_mem o d
  rcases p.2.2 _ _ t l with e|e|e
  · exact e
  · exact (not_self (x.lt z (ord_mem p l) e)).elim
  exact (not_self (z.lt x (ord_mem p t) e)).elim

def packedBit (V : ZFCModel.{0}) (κ α f y : V.obj) :=
  ∃ i, V.mem i κ ∧ shiftClosed V i ∧ V.mem α i ∧ ∃ a, V.mem a α ∧
    (∃ x, V.atPair f i x ∧ V.mem a x) ∧ ∃ F, shiftGraph V i a y F

theorem packedBit.build (V : ZFCModel.{0}) (κ α f : V.obj) :
    ∃ B, ∀ y, V.mem y B ↔ V.mem y κ ∧ packedBit V κ α f y := by
  exact V.cut κ (push κ (push α (V.env f))) (fun s =>
    packedBit V (s 1) (s 2) (s 3) (s 0)) (by unfold packedBit shiftClosed shiftGraph shiftRow; sets16410)

end IU13B2.Dyadic.InternalTree.Loom
