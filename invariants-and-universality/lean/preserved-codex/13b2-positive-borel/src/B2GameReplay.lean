import B2GameMaps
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
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

structure roundMaps (V : ZFCModel.{0}) (Z L₀ L₁ D₀ E₀ E₁ R₀ R₁ : V.obj) : Prop where
  bound : ∃ Θ, V.Map R₀ V.omega Θ ∧ V.Map R₁ V.omega Θ
  base : ∀ i, V.mem i V.omega → V.Map (V.app R₀ i) (V.app L₀ V.empty) (V.app L₀ i)
  mark : ∀ i, V.mem i V.omega → V.Map (V.app R₁ i) (V.app L₀ V.empty) (V.app L₁ i)
  start : ∀ x, V.mem x (V.app L₀ V.empty) → V.app (V.app R₀ V.empty) x = x
  first : ∀ i x, V.mem i V.omega → V.app D₀ i = V.empty → V.mem x (V.app L₀ V.empty) →
    V.app (V.app R₁ i) x = V.app (V.app E₀ i) x
  fromOld : ∀ i j x, V.mem i V.omega → V.mem j i → V.app D₀ i = V.succ (V.app Z j) →
    V.mem x (V.app L₀ V.empty) → V.app (V.app R₁ i) x =
      V.app (V.app E₀ i) (V.app (V.app R₁ j) x)
  back : ∀ i x, V.mem i V.omega → V.mem x (V.app L₀ V.empty) →
    V.app (V.app R₀ (V.succ i)) x = V.app (V.app E₁ i) (V.app (V.app R₀ i) x)

theorem roundMaps.combine (a : roundMaps V Z L₀ L₁ D₀ E₀ E₁ R₀ R₁)
    (h : earlierPlace V Z D₀) (c : doubleClock V Z) (s₄ : linkSeries V L D E U U₁)
    (l : woven V Z L L₀ L₁) (t : woven V Z D D₀ Z) (g : woven V Z E E₀ E₁) :
    ∃ R, rootRoutes V L D E R ∧ woven V Z R R₀ R₁ := by
  obtain ⟨_,r₀,r₁⟩ := a.bound
  obtain ⟨R,m,r⟩ := c.weave r₀ r₁
  change woven V Z R R₀ R₁ at r
  refine ⟨R,storedRoute.elementary s₄ ⟨⟨_,m⟩,?_,?_,?_⟩,r⟩
  · intro k w
    rw [l.start c]
    obtain ⟨i,b,rfl|rfl⟩ := c.cover _ w
    · rw [(r _ b).1,(l _ b).1]
      exact a.base _ b
    rw [(r _ b).2,(l _ b).2]
    exact a.mark _ b
  · rw [l.start c,r.start c]
    exact a.start
  intro k x w y
  rw [l.start c] at y
  obtain ⟨i,b,rfl|rfl⟩ := c.cover _ w
  · rw [(r _ b).2,(t _ b).1,(g _ b).1]
    rcases h _ b with e|⟨j,u,e⟩
    · rw [e,r.start c,a.start _ y]
      exact a.first _ _ b e y
    rw [e,(r _ (V.omega_ord.1 _ b _ u)).2]
    exact a.fromOld _ _ _ b u e y
  rw [r.next c b,(t _ b).2,(g _ b).2,(r _ b).1]
  exact a.back _ _ b y

end IU13B2.Dyadic.InternalTree.Loom
