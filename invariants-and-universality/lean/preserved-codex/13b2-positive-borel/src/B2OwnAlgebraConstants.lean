import B2OwnAlgebraIndex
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


def containsConstants (V : ZFCModel.{0}) (κ W X A : V.obj) :=
  ∀ x, V.mem x X → ∃ f, V.mem f A ∧ ∀ n, V.mem n V.omega →
    wordOperation V κ W n f ∧ ∀ t, risingTuple V n κ t → V.app f t = x

theorem graphBank.constants (d : V.Product V.omega κ D) (q : V.Product (V.power D) W Q)
    (l : V.sub X W) :
    ∃ L, ∀ B A, graphBank V B Q A → V.sub X B → takesValues V B L →
      containsConstants V κ W X A := by
  obtain ⟨_,a⟩ := V.relate X Q (V.env X)
    (fun s => ∃ t y, s 1 = V.ordered t y ∧ y = s 0) (by sets16410)
  obtain ⟨L,r⟩ := graphSections.build (P := fun x _ y => y = x) q a
  refine ⟨L,?_⟩
  intro B A g s e x u
  exact ⟨_,g.image e r.1 u (s _ u),fun _ w =>
    graphSections.operation r d u w (fun _ => x) (fun _ _ => ⟨l _ u,fun _ => Iff.rfl⟩)⟩

theorem finiteRow.inside (h : Inaccessible V κ) (v : levels V κ H)
    (w : V.mem n V.omega) (m : V.Map t₀ n κ) : V.mem t₀ (V.app H κ) := by
  have d := h.1.1.1 _ h.2.1 _ w
  obtain ⟨b,k,q⟩ := regularSmallImage h.2.2.1 d (V.refl_bound _) m
  exact rank_map_mem h v (v.ordinals h.1.1 (at_top _ _) _ d)
    (v.ordinals h.1.1 (at_top _ _) _ k) ⟨m.1,fun _ a => ⟨q _ a,(m.2 _ a).2⟩⟩

def containsRows (V : ZFCModel.{0}) (κ W A : V.obj) :=
  ∃ f, V.mem f A ∧ ∀ n, V.mem n V.omega →
    wordOperation V κ W n f ∧ ∀ t, risingTuple V n κ t → V.app f t = t

theorem graphBank.rows (h : Inaccessible V κ) (v : levels V κ H)
    (d : V.Product V.omega κ D) (q : V.Product (V.power D) (V.app H κ) Q) :
    ∃ L, ∀ B A, graphBank V B Q A → V.sub V.omega B → takesValues V B L →
      containsRows V κ (V.app H κ) A := by
  obtain ⟨_,a⟩ := V.relate V.omega Q (V.env Q)
    (fun s => ∃ t y, s 1 = V.ordered t y ∧ y = t) (by sets16410)
  obtain ⟨L,r⟩ := graphSections.build (P := fun _ t y => y = t) q a
  have k := V.laws.infinity.1.1
  refine ⟨L,?_⟩
  intro B A g s e
  exact ⟨_,g.image e r.1 k (s _ k),fun _ w => graphSections.operation r d k w id
    (fun _ u => ⟨finiteRow.inside h v w u.1,fun _ => Iff.rfl⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
