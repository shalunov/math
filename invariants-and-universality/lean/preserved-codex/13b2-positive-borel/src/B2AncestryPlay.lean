import B2AncestryArrows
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}

structure localTurns (V : ZFCModel.{0}) (D E R P T J₁ z f X A₁ B d : V.obj) : Prop where
  saved : ∃ Ω, V.Map A₁ V.omega Ω
  words : ∃ Ω, V.Map B X Ω
  lengths : V.Map d V.omega V.omega
  start : V.app A₁ V.empty = z
  opening : ¬V.mem V.empty X
  step : ∀ n, V.mem n V.omega → ¬ V.mem (V.succ n) X →
    ¬V.mem (V.app D n) X ∧
    finiteRun V (V.app (V.app R (V.succ n)) P) (V.app (V.app R (V.succ n)) T)
      (V.app (V.app R (V.succ n)) J₁) (V.app (V.app R (V.succ n)) f)
      (V.app (V.app E n) (V.app A₁ (V.app D n))) (V.app A₁ (V.succ n))
  extend : ∀ n, V.mem n V.omega → V.mem (V.app D n) X →
    V.mem (V.app d (V.app D n)) (V.app d (V.succ n)) ∧
      V.sub (V.app (V.app E n) (V.app B (V.app D n))) (V.app B (V.succ n))

theorem localTurns.mount (v : localTurns V D E R P T J₁ z f X A₁ B d)
    (s₄ : linkSeries V L D E U U₁) (r : rootRoutes V L D E R)
    (p : fixedFrame V L I J U F) (a : immediateArrow V D E I J)
    (q : planIn V (V.app L V.empty) P T J₁ z G₁ K F₁ A f) :
    runProgram V L I J U F P T J₁ z G₁ K F₁ A f X A₁ ∧
      ∀ n j, V.mem n V.omega → StageArrow V J V.empty n j → V.app R n = j := by
  obtain ⟨R',r',b⟩ := p.rootRoutes s₄ a
  have g n j w h := (r.agree s₄ r' (n:=n) w).trans (b n j w h)
  refine ⟨⟨p,q,v.saved,v.start,v.opening,?_,?_⟩,g⟩
  · intro k m _ u c off
    obtain ⟨j,h⟩ := p.diagram.arrow _ _ (V.omega_ord.1 _ (V.laws.infinity.1.2 _ u) _
      (p.forward _ _ c.1)) (V.laws.infinity.1.2 _ u) (.inr c.1)
    rw [((a _ _ _ u).mp ⟨c,h⟩).1]
    exact (v.step _ u off).1
  intro k m j y _ u c h w off
  obtain ⟨rfl,rfl⟩ := (a _ _ _ u).mp ⟨c,h⟩
  rw [← g _ _ (V.laws.infinity.1.2 _ u) w]
  exact (v.step _ u off).2

end IU13B2.Dyadic.InternalTree.Loom
