import B2PaddedLinks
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

structure paddedMaps (V : ZFCModel.{0}) (Δ J L₀ L₁ D₀ E₀ E₁ R₀ R₁ : V.obj) : Prop where
  bound : ∃ Θ, V.Map R₀ V.omega Θ ∧ V.Map R₁ V.omega Θ
  base : ∀ i, V.mem i V.omega → V.Map (V.app R₀ i) (V.app L₀ V.empty) (V.app L₀ i)
  mark : ∀ i, V.mem i V.omega → V.Map (V.app R₁ i) (V.app L₀ V.empty) (V.app L₁ i)
  start : ∀ x, V.mem x (V.app L₀ V.empty) → V.app (V.app R₀ V.empty) x = x
  skip : ∀ i, V.mem i V.omega → ¬V.mem i Δ → V.app R₀ i = V.app R₁ i
  fromOld : ∀ i j x, V.mem i V.omega → V.mem i Δ → issuedFrom V J D₀ i j →
    V.mem x (V.app L₀ V.empty) → V.app (V.app R₁ i) x =
      V.app (V.app E₀ i) (V.app (V.app R₁ j) x)
  back : ∀ i x, V.mem i V.omega → V.mem x (V.app L₀ V.empty) →
    V.app (V.app R₀ (V.succ i)) x = V.app (V.app E₁ i) (V.app (V.app R₀ i) x)

theorem paddedMaps.combine (r : paddedMaps V Δ J L₀ L₁ D₀ E₀ E₁ R₀ R₁)
    (s : paddedLinks V Δ Z J L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω)
    (p : roundClock V Δ Z J)
    (h : linkSeries V L D E U U₁) (l : spliced V Z J L L₀ L₁)
    (a : spliced V Z J D D₀ Z) (c : spliced V Z J E E₀ E₁) :
    ∃ R, rootRoutes V L D E R ∧ spliced V Z J R R₀ R₁ := by
  obtain ⟨_,u,v⟩ := r.bound
  obtain ⟨R,m,b⟩ := p.zip u v r.skip
  refine ⟨R,storedRoute.elementary h ⟨⟨_,m⟩,?_,?_,?_⟩,b⟩
  · intro k w
    rw [l.start p]
    obtain ⟨i,t,rfl|rfl⟩ := p.cover _ w
    · rw [(b _ t).1,(l _ t).1]
      exact r.base _ t
    rw [(b _ t).2,(l _ t).2]
    exact r.mark _ t
  · rw [l.start p,b.start p]
    exact r.start
  intro k x w z
  rw [l.start p] at z
  obtain ⟨i,y,⟨rfl,t⟩|rfl⟩ := p.split w
  · obtain ⟨j,g,_⟩ := (s.outward _ y t).2
    rw [(a _ y).1,g.2,(b _ (V.omega_ord.1 _ y _ g.1)).2,(c _ y).1,
      ← p.issue _ y t,(b _ y).2]
    exact r.fromOld _ _ _ y t g z
  rw [b.next p y,(a _ y).2,(c _ y).2,(b _ y).1]
  exact r.back _ _ y z

end IU13B2.Dyadic.InternalTree.Loom
