import B2ChartTrace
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


/-- A single set of data for the attempt associated to one endpoint k.
    Both the target and the transported root are read from the diagrams. -/
def chartRecord (V : ZFCModel.{0}) (w z I J L I' J' E π R k t : V.obj) :=
  ∃ n p g a j ρ Q c, t = V.ordered n a ∧ a = V.ordered p g ∧ chartPath V w z I k n p ∧
    StageArrow V J z k j ∧ SeedPullFunc V π j ρ ∧ V.atPair L k Q ∧ V.atPair R k c ∧
    ActualAttemptNode V w z I' E J' ρ Q t ∧
      ∀ i σ, V.atPair g i σ → NodeCanonicalRow V n E J' k c i σ

theorem chartRecord.form (V : ZFCModel.{0}) :
    V.D (fun s => chartRecord V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
      (s 6) (s 7) (s 8) (s 9) (s 10) (s 11)) := by
  unfold chartRecord chartPath TreeStep ActualAttemptNode StageArrow SeedPullFunc
    NodeCanonicalRow AttemptCanonicalRead AttemptPrefixDomain AttemptAtomic LevyGraph
  sets16410


end IU13B2.Dyadic.InternalTree.Loom
