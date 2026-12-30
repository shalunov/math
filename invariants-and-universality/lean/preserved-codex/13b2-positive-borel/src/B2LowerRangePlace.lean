import B2LowerRangeRows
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
variable (lt : V.atPair I k n) (ar : StageArrow V J k n j)
variable (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
variable (a₀' : sameLower s₁ X (V.app j (V.app D k)) b Y (V.app D m) e C μ ℓ η A' T' p i' g₁)
variable (eq : ∀ z, V.mem z X → V.app b z = V.app j (V.app c z))
variable (names : V.mem (V.app e s₁.I) A)

include s₃ kw nw mw lt ar u₁ u₂ a₀' eq names in
theorem stagePreparation.placeRow
    (v : NominalSpan V (V.app D k) (V.app j (V.app D k)) j (V.app e s₁.I))
    (w : V.mem y A) (z : V.mem y (V.app j (V.app D k))) : V.mem y A' := by
  have h := s₃.collapsed.copy.placed
  have a := h.tree.diagram.admissible _ _ _ kw nw (.inr lt) ar
  have t := h.tree.diagram.ranks _ kw
  obtain ⟨g,ga,gd,r⟩ := h.hull.selectedRow h.choice (s₃.member kw).1 names
    (h.issued kw nw ar) a.1 (t _ (s₃.full.2 _ kw).1) v w z
  obtain ⟨m₁,j₁⟩ := s₃.pulled kw u₁ ga gd
  have q := eq _ m₁
  rw [j₁] at q
  have d := a₀'.span
  rcases r with r|⟨l,la,ls,r,pr⟩
  · rw [← r,← q,← d.arrows _ m₁]
    exact (d.low.2 _ (d.forward.map.2 _ m₁).1).1
  have b₀ := a₀'.data.selected.names
  obtain ⟨m₂,y₂⟩ := s₃.pulled mw u₂ la (u₂.full _ (u₂.lift.1.2 _ b₀).1 _ ls)
  have l₀ := (u₂.lift.mem_iff m₂ b₀).mp (by rwa [y₂])
  exact (d.contains m₁ l₀ (by rw [q,y₂]; exact r) (by rw [q,y₂]; exact pr)).1

end IU13B2.Dyadic.InternalTree.Loom
