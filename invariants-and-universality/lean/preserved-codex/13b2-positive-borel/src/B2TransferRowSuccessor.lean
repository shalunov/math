import B2TransferRowWitness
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


theorem upperPath.traceRow
    (p : upperPath V D X j δ W) (c : chartLists V D)
    (e : V.mem η δ) (u : V.mem A X) (t : stageLevel V X η A)
    (nw : V.mem n V.omega) (b : codes V n X U) (d : codes V n T Q)
    (v : pairedRelation V n X T U Q E F)
    (l : V.mem P A) (fx : V.mem f X) (m : V.Map f P U) :
    ∃ B, V.mem B X ∧ V.sub B P ∧ ∀ x, V.mem x P → (V.mem x B ↔ V.mem (V.app f x) E) := by
  obtain ⟨R,a⟩ := V.map_space n D
  have r : codes V n D R := a
  obtain ⟨C,z⟩ := v.preceding r b d
  exact p.cell nw r b z e u t l fx m (c.moved p.target p.arrow)

theorem upperPath.alterRow
    (p : upperPath V D X j δ W) (c : chartLists V D)
    (e : V.mem η δ) (u : V.mem A X) (t : stageLevel V X η A)
    (nw : V.mem n V.omega) (b : codes V n X U) (d : codes V n T Q)
    (v : pairedRelation V n X T U Q E F)
    (l : V.mem P A) (fx : V.mem f X) (m : V.Map f P U)
    (iw : V.mem i n) (q : IU13B1.Large.project V n X E i L) :
    ∃ g, V.mem g X ∧ V.Map g P U ∧ ∀ x, V.mem x P →
      IU13B1.Large.column V n X (V.app f x) (V.app g x) i ∧
      (V.mem (V.app f x) L ↔ V.mem (V.app g x) E) := by
  obtain ⟨R,a⟩ := V.map_space n D
  have r : codes V n D R := a
  obtain ⟨C,z⟩ := v.preceding r b d
  exact p.variation nw r b z e u t l fx m c iw q

end IU13B2.Dyadic.InternalTree.Loom
