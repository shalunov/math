import B2WideAction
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


theorem wideChart.tuple (h : wideChart V P A T f κ) (nw : V.mem n V.omega)
    (m : V.Map a n X) (z : ∀ k, V.mem k n → V.mem (V.app a k) A) : V.mem a A :=
  chartFinite h.nats h.c.hull.pairs h.rules.1 _ nw a
    ⟨m.1,fun k u => ⟨z k u,(m.2 k u).2⟩⟩

theorem chartOn.wideHullTuple (p : chartOn V f X π) (h : wideChart V P A T f κ)
    (nw : V.mem n V.omega) (m : V.Map a n (V.app f X)) (l : V.Map b n X)
    (r : ∀ i, V.mem i n → V.app b i = V.app π (V.app a i)) : V.mem b A := by
  apply h.tuple nw l
  intro i u
  rw [r _ u]
  exact (p.wideLands h (m.2 _ u).1).1

theorem chartOn.wideLower (p : chartOn V f X π) (h : wideChart V P A T f κ)
    (b : V.mem X A) (nw : V.mem n V.omega) (m : V.Map a n X) (v : V.mem a A) :
    ∃ q, V.Map q n (V.app f X) ∧ ∀ i, V.mem i n → V.app a i = V.app π (V.app q i) := by
  have d i (z : V.mem i n) := h.entry m v (h.nats _ (V.omega_ord.1 _ nw _ z)) z
  have g : V.Map a n A := ⟨m.1,fun i z => ⟨d _ z,(m.2 _ z).2⟩⟩
  obtain ⟨q,j,r⟩ := actual_seed_pull_function g h.c.maps.1
  have eq i (z : V.mem i n) := seed_pull_function_read g h.c.maps.1 j r z
  refine ⟨q,⟨j.1,fun i z => ⟨?_,(j.2 _ z).2⟩⟩,?_⟩
  · rw [eq _ z]
    exact (h.c.reflects (d _ z) b).mpr (m.2 _ z).1
  intro i z
  rw [eq _ z,p.wideRead h (d _ z) (m.2 _ z).1 b]

theorem chartOn.wideColumn (p : chartOn V f X π) (h : wideChart V P A T f κ)
    (m : V.Map a n (V.app f X)) (l : V.Map b n X)
    (r : ∀ i, V.mem i n → V.app b i = V.app π (V.app a i))
    (s : V.Map u n (V.app f X)) (t : V.Map v n X)
    (e : ∀ i, V.mem i n → V.app v i = V.app π (V.app u i)) :
    IU13B1.Large.column V n (V.app f X) a u i ↔ IU13B1.Large.column V n X b v i := by
  constructor
  · intro g
    refine ⟨l,t,?_⟩
    intro k w q
    rw [r _ w,e _ w,g.2.2 k w q]
  intro g
  refine ⟨m,s,?_⟩
  intro k w q
  apply p.wideInj h _ _ (m.2 _ w).1 (s.2 _ w).1
  rw [← r _ w,← e _ w,g.2.2 k w q]




end IU13B2.Dyadic.InternalTree.Loom
