import B2OwnShiftFoundation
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


structure wordCollapse (V : ZFCModel.{0}) (U R T π : V.obj) : Prop where
  wf : InternallyWellFounded V U R
  map : V.Map π U T
  onto : V.Onto π U T
  edge : ∀ x, V.mem x U → ∀ b, V.mem b (V.app π x) ↔
    ∃ y, V.mem y U ∧ V.atPair R y x ∧ V.app π y = b

theorem wordSystem.collapse (r : wordSystem V κ J W U N Z F)
    (o : V.Ordinal κ) (b : orderedBlock V V.omegaOne J f)
    (p : V.Rel U U R (wordPred V J Z F)) : ∃ T π, wordCollapse V U R T π := by
  have w := r.well_founded o b p
  obtain ⟨T,π,c,u⟩ := actual_internal_collapse_total w
  have m := c.2.1.map
  refine ⟨T,π,w,m,u,?_⟩
  intro x v t
  rw [c.2.2.2 _ _ (m.2 _ v).2]
  constructor
  · rintro ⟨y,a,d,e⟩
    exact ⟨_,a,d,map_at m e⟩
  rintro ⟨y,a,d,rfl⟩
  exact ⟨_,a,d,(m.2 _ a).2⟩

theorem wordCollapse.tr (c : wordCollapse V U R T π) : V.isTrans T := by
  intro x m y n
  obtain ⟨z,u,rfl⟩ := c.onto _ m
  obtain ⟨w,l,_,rfl⟩ := (c.edge _ u _).mp n
  exact (c.map.2 _ l).1

def wordTwin (V : ZFCModel.{0}) (U R x y : V.obj) :=
  ∀ z, V.mem z U → (V.atPair R z x ↔ V.atPair R z y)

def wordCongruence (V : ZFCModel.{0}) (U R : V.obj) :=
  ∀ x y, V.mem x U → V.mem y U → wordTwin V U R x y →
    ∀ z, V.mem z U → (V.atPair R x z ↔ V.atPair R y z)

end IU13B2.Dyadic.InternalTree.Loom
