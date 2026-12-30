import B2AnchorActual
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



/-- The two rank cuts, the low calibration and the membership quotient.
    X is the earlier model on which the new arrow must act. -/
structure fiberModel (V : ZFCModel.{0}) (η H σ H' A B X T f I K Z P E F W p ℓ : V.obj) : Prop where
  low : Inaccessible V η
  col : levels V η H
  first : A = V.app H η
  high : Inaccessible V σ
  later : levels V σ H'
  second : X = V.app H' σ
  labels : ∀ s, V.mem s I ↔ DistinctFiniteSeed V ℓ s
  tuples : ∀ s, V.mem s K → ∃ n k, V.mem n V.omega ∧ V.Map s n k
  domain : V.mem K X
  base : seedBridge V A B f I K Z P E F
  reps : subtreeRoster V X I K E W
  target : V.isTrans T
  map : V.Map p W T
  onto : V.Onto p W T
  mem : subtreeMembership V F p

structure fiberIndex (V : ZFCModel.{0}) (I K f a D : V.obj) : Prop where
  label : V.mem a I
  sub : V.sub D K
  hit : V.mem a (V.app f D)

def fiberValue (V : ZFCModel.{0}) (p g a : V.obj) := V.app p (V.ordered g a)

variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.ambient : V.isTrans X := c₀.second.symm ▸ c₀.later.trans c₀.high.1.1 (at_top _ _)

include c₀ in
theorem fiberModel.lowSubset (d : V.sub D K) : V.mem D A := by
  rw [c₀.first]
  exact rank_subset_mem c₀.col (c₀.first ▸ c₀.base.small) d

include c₀ in
theorem fiberModel.highRow {g : V.obj} (d : V.sub D K) (m : V.Map g D X) : V.mem g X := by
  have e := c₀.second
  rw [e] at m ⊢
  exact returnClosed.rank c₀.high c₀.later (e ▸ c₀.domain) (V.pair D g)
    _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) d _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) m


end IU13B2.Dyadic.InternalTree.Loom
