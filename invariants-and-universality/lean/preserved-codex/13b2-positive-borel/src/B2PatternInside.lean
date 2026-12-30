import B2ContinuousAnswer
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


theorem chartHull.doubleton (h : chartHull V P A T f)
    (a : V.mem x A) (b : V.mem y A) : V.mem (V.pair x y) A := by
  have u := h.rules.1 _ _ (h.rules.1 _ _ (h.nats _ V.laws.infinity.1.1) a) b
  have e : V.adjoin (V.adjoin V.empty x) y = V.pair x y := by
    apply V.laws.ext
    intro z
    rw [V.adjoin_iff,V.adjoin_iff,V.laws.pair_spec]
    simp only [V.laws.empty_spec,false_or]
  rwa [e] at u

theorem framePlacement.arrowValue (p₀ : framePlacement V L I J U F P A T f)
    (iw : V.mem i V.omega) (kw : V.mem k V.omega) (l : TreeStep V I i k)
    (ar : StageArrow V J i k j)
    (a : V.mem x A) (m : V.mem x (V.app L i)) :
    V.mem (V.app j x) A ∧ V.mem (V.app j x) (V.app L k) ∧
    V.atPair (V.app f J) (V.ordered i k) (V.app f j) ∧
    V.atPair (V.app f j) (V.app f x) (V.app f (V.app j x)) := by
  have h := p₀.hull
  have jm := p₀.issued iw kw ar
  have g := (p₀.tree.diagram.admissible _ _ _ iw kw l ar).1
  have y := h.entry g jm a m
  obtain ⟨_,rfl,r⟩ := (h.arrow p₀.arrows iw kw jm).mpr ar
  exact ⟨y,(g.2 _ m).1,r,(h.c.graph_entry jm a y).mpr (g.2 _ m).2⟩

theorem framePlacement.memberValue (p₀ : framePlacement V L I J U F P A T f)
    (iw : V.mem i V.omega) (a : V.mem x A) (m : V.mem x (V.app L i)) :
    V.mem (V.app f x) (V.app (V.app f L) i) := by
  rw [p₀.read iw]
  exact (p₀.hull.c.reflects a (p₀.nodes iw)).mpr m

end IU13B2.Dyadic.InternalTree.Loom
