import B2ShiftPlanProgram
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

variable (s₄ : runProgram V L I J U F P T E z G₁ K F₁ A f X D)

include s₄ in
theorem runProgram.inside (w : V.mem n V.omega) (off : ¬ V.mem n X)
    (g : StageArrow V J V.empty n b) : V.mem (V.app D n) (V.app b G₁) := by
  obtain ⟨_,m⟩ := s₄.positions
  obtain ⟨Y,d⟩ := V.cut V.omega (push X (push J (push G₁ (push D (V.env V.empty)))))
    (fun s => ¬V.mem (s 0) (s 1) ∧ ∃ b x y, StageArrow V (s 2) (s 5) (s 0) b ∧
      V.atPair b (s 3) y ∧ V.atPair (s 4) (s 0) x ∧ ¬V.mem x y) (by unfold StageArrow; sets16410)
  change ∀ n, V.mem n Y ↔ V.mem n V.omega ∧ ¬V.mem n X ∧ ∃ b x y, StageArrow V J V.empty n b ∧
    V.atPair b G₁ y ∧ V.atPair D n x ∧ ¬V.mem x y at d
  have h := s₄.frame
  have z₀ := V.laws.infinity.1.1
  have atRoot {n b} (nm : V.mem n V.omega) (a : StageArrow V J V.empty n b) :=
    ((h.diagram.admissible _ _ _ z₀ nm (h.root _ nm) a).1.2 _ s₄.base.region).2
  by_contra no
  have y := (d _).mpr ⟨w,off,_,_,_,g,atRoot w g,(m.2 _ w).2,no⟩
  obtain ⟨u,t,q⟩ := V.laws.foundation _ (nonempty_set y)
  obtain ⟨v,l,j,x,y,a,p,e,c⟩ := (d _).mp t
  rw [← map_at m e,← map_at (h.diagram.admissible _ _ _ z₀ v (h.root _ v) a).1 p] at c
  apply c
  rcases omega_split v with rfl|⟨m',mw,rfl⟩
  · rw [s₄.start,fixedReflexive h.diagram z₀ a _ s₄.base.region]
    exact s₄.base.plan.start
  obtain ⟨k,r⟩ := h.pred _ mw
  have b₁ := h.forward _ _ r.1
  have kw := V.omega_ord.1 _ v _ b₁
  obtain ⟨i,h₁⟩ := h.diagram.arrow _ _ z₀ kw (h.root _ kw)
  obtain ⟨j',h₂⟩ := h.diagram.arrow _ _ kw v (.inr r.1)
  have ks := s₄.prior _ _ kw mw r l
  have step : V.mem (V.app D k) (V.app i G₁) := by
    by_contra no₁
    exact q _ b₁ ((d _).mpr ⟨kw,ks,_,_,_,h₁,atRoot kw h₁,(m.2 _ kw).2,no₁⟩)
  exact (s₄.advance kw mw r h₁ h₂ a l step).1

end IU13B2.Dyadic.InternalTree.Loom
