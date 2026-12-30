import B2ShiftPlanRun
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


variable {J₁ d₁ d₂ U₁ F₁ F₂ O₁ : V.obj}

structure runProgram (V : ZFCModel.{0}) (L I J U F P T E z G₁ K F₁ A f X D : V.obj) : Prop where
  frame : fixedFrame V L I J U F
  base : planIn V (V.app L V.empty) P T E z G₁ K F₁ A f
  positions : ∃ C, V.Map D V.omega C
  start : V.app D V.empty = z
  inactive : ¬ V.mem V.empty X
  prior : ∀ k m, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
    ¬V.mem (V.succ m) X → ¬V.mem k X
  legal : ∀ k m j b, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
    StageArrow V J k (V.succ m) j → StageArrow V J V.empty (V.succ m) b →
    ¬V.mem (V.succ m) X →
    finiteRun V (V.app b P) (V.app b T) (V.app b E) (V.app b f)
      (V.app j (V.app D k)) (V.app D (V.succ m))

variable (s₄ : runProgram V L I J U F P T E z G₁ K F₁ A f X D)

include s₄ in
theorem runProgram.shifted (a : V.mem n V.omega) (g : StageArrow V J V.empty n b) :
    planIn V (V.app L n) (V.app b P) (V.app b T) (V.app b E) (V.app b z)
      (V.app b G₁) (V.app b K) (V.app b F₁) (V.app b A) (V.app b f) := by
  have e := V.laws.infinity.1.1
  have d := s₄.frame.diagram
  exact s₄.base.image (d.admissible _ _ _ e a (s₄.frame.root _ a) g)
    (d.ranks _ e) (d.ranks _ a)

include s₄ in
theorem runProgram.advance (w : V.mem k V.omega) (m₀ : V.mem m V.omega)
    (p : chartPred V I k m) (u : StageArrow V J V.empty k i)
    (v : StageArrow V J k (V.succ m) j) (q : StageArrow V J V.empty (V.succ m) b)
    (off : ¬ V.mem (V.succ m) X) (inside : V.mem (V.app D k) (V.app i G₁)) :
    V.mem (V.app D (V.succ m)) (V.app b G₁) ∧
    V.mem (V.app (V.app b F₁) (V.app D (V.succ m)))
      (V.app j (V.app (V.app i F₁) (V.app D k))) := by
  have l := V.laws.infinity.1.2 _ m₀
  have d := s₄.frame.diagram
  have e := d.admissible _ _ _ w l (.inr p.1) v
  have t := d.cocycle _ _ _ _ _ _ V.laws.infinity.1.1 w l
    (s₄.frame.root _ w) (.inr p.1) u v q
  have y := s₄.shifted w u
  have a := s₄.shifted l q
  have z₁ : V.mem (V.app j (V.app D k)) (V.app b G₁) := by
    rw [t _ s₄.base.region]
    exact (e.mem_iff (d.ranks _ w _ y.region _ inside) y.region).mpr inside
  have j₁ := e.atPair_iff (d.ranks _ w) (d.ranks _ l) y.ranks
    (d.ranks _ w _ y.ranks _ (y.plan.ranks.2 _ inside).2)
  rw [← t _ s₄.base.ranks] at j₁
  rw [← map_at a.plan.ranks (j₁.mpr (y.plan.ranks.2 _ inside).2)]
  exact a.plan.run z₁ (s₄.legal _ _ _ _ w m₀ p v q off)

end IU13B2.Dyadic.InternalTree.Loom
