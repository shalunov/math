import B2PatternNeighbors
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


theorem adjacentLabels.compose (a : adjacentLabels V L I J X W d)
    (p₀ : fixedFrame V L I J U F)
    (off : ∀ i, V.mem i V.omega → ¬ V.mem i X → V.Ordinal (V.app W i))
    (iw : V.mem i V.omega) (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (ik : V.atPair I i k) (kn : V.atPair I k n)
    (ar : StageArrow V J i k j) (br : StageArrow V J k n b) (gr : StageArrow V J i n e)
    (h₁ : labelLink V X i k (V.app d i) (V.app d k) (V.app j (V.app W i)) (V.app W k))
    (h₂ : labelLink V X k n (V.app d k) (V.app d n) (V.app b (V.app W k)) (V.app W n)) :
    labelLink V X i n (V.app d i) (V.app d n) (V.app e (V.app W i)) (V.app W n) := by
  have r := p₀.diagram
  have v := (r.admissible _ _ _ iw kw (.inr ik) ar).1.2 _ (a.old _ iw)
  have t := r.admissible _ _ _ kw nw (.inr kn) br
  have tx := r.ranks _ kw
  have ty := r.ranks _ nw
  rw [r.cocycle _ _ _ _ _ _ iw kw nw (.inr ik) (.inr kn) ar br gr _ (a.old _ iw)]
  constructor
  · intro u
    obtain ⟨km,lt,s'⟩ := h₁.1 u
    obtain ⟨nm,g,q⟩ := h₂.1 km
    have y := (t.sub_iff tx ty v.1 (a.old _ kw)).mpr s'
    exact ⟨nm,(ord_mem V.omega_ord (a.sizes.2 _ nw).1).1 _ g _ lt,fun _ w => q _ (y _ w)⟩
  intro mi mn
  have mk : ¬ V.mem k X := fun km => mn (h₂.1 km).1
  have p := (t.mem_iff (a.old _ kw) v.1).mpr (h₁.2 mi mk)
  have z := t.map_ordinal ty v.1 ((r.admissible _ _ _ iw kw (.inr ik) ar).map_ordinal tx
    (a.old _ iw) (off _ iw mi))
  exact z.1 _ p _ (h₂.2 mk mn)

end IU13B2.Dyadic.InternalTree.Loom
