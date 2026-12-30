import B2ChartBeyond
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


def chartPred (V : ZFCModel.{0}) (I k n : V.obj) :=
  V.atPair I k (V.succ n) ∧ ∀ i, V.atPair I i (V.succ n) → TreeStep V I i k

def chartForward (V : ZFCModel.{0}) (I : V.obj) :=
  ∀ i j, V.atPair I i j → V.mem i j

theorem chartPred.early (p : chartPred V I k n) (w : chartForward V I)
    (nw : V.mem n V.omega) : V.mem k V.omega ∧ (V.mem k n ∨ k = n) :=
  ⟨V.omega_ord.1 _ (V.laws.infinity.1.2 _ nw) _ (w _ _ p.1),(V.mem_succ _ _).mp (w _ _ p.1)⟩

theorem chartHull.forward (h : chartHull V P A T f) (ia : V.mem I A)
    (w : chartForward V I) : chartForward V (V.app f I) := by
  intro i j z
  obtain ⟨x,y,u,v,rfl,rfl,e⟩ := h.fromPair ia z
  exact (h.c.reflects u v).mpr (w _ _ e)

theorem chartHull.transitive (h : chartHull V P A T f) (ia : V.mem I A)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k) :
    ∀ i j k, V.atPair (V.app f I) i j → V.atPair (V.app f I) j k → V.atPair (V.app f I) i k := by
  intro i j k l r
  obtain ⟨x,y,u,v,rfl,rfl,e⟩ := h.fromPair ia l
  obtain ⟨y',z,m,n,a,rfl,b⟩ := h.fromPair ia r
  have t := h.c.injective _ _ m v a
  exact (h.c.graph_entry ia u n).mpr (tr _ _ _ e (t ▸ b))

theorem chartHull.predecessor (h : chartHull V P A T f) (ia : V.mem I A)
    (w : chartForward V I) (nw : V.mem n V.omega) :
    chartPred V (V.app f I) k n ↔ chartPred V I k n := by
  have d := h.forward ia w
  have z := V.laws.infinity.1.2 _ nw
  constructor
  · intro p
    have kw := (p.early d nw).1
    refine ⟨(h.order ia kw z).mp p.1,?_⟩
    intro i t
    have iw := V.omega_ord.1 _ z _ (w _ _ t)
    exact (p.2 i ((h.order ia iw z).mpr t)).imp_right (h.order ia iw kw).mp
  intro p
  have kw := (p.early w nw).1
  refine ⟨(h.order ia kw z).mpr p.1,?_⟩
  intro i t
  have iw := V.omega_ord.1 _ z _ (d _ _ t)
  exact (p.2 i ((h.order ia iw z).mp t)).imp_right (h.order ia iw kw).mpr


end IU13B2.Dyadic.InternalTree.Loom
