import B2SectionLocalOrigin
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


variable {P₁ U₁ : V.obj}

theorem stagePreparation.liftRows
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (nw : V.mem n V.omega)
    (g : innerEmbedding V T' B F') (a : strictCarrier V B) (z : V.mem (V.app D n) B)
    (access : ∀ y, V.mem y A → V.mem y B →
      ∃ x, V.mem x T' ∧ V.app F' x = y ∧ codedChoice V P₁ Q' U₁ H x) :
    ∃ Z t, representedSegment V T' F' (V.app D n) (V.app Q n) (V.app R n) Z t ∧
      sectionRows V (V.app Q n) P₁ Q' U₁ H t := by
  obtain ⟨Z,m,eq,_⟩ := access _ (s₃.member nw).1 z
  obtain ⟨r,e₀,g₀⟩ := a.restrict g m
  rw [eq] at e₀
  have ty : V.isTrans Z := by
    have w : relativeTicket V (fun _ s => V.isTrans (s 0)) := by
      apply relativeTicket.inside
      apply relativeTicket.sub
    exact (g.read w (V.env Z) (fun _ => m)).mpr
      (show V.isTrans (V.app F' Z) by rw [eq]; exact (s₃.full.2 _ nw).2.2)
  have cp := s₃.collapsed.copy
  have h := cp.placed
  have t := cp.nodes _ nw
  have l := (s₃.small.2 _ nw).1
  rw [h.read nw] at l
  have b₀ := h.tree.diagram.ranks _ nw
  have v₁ := t.elementary h.hull (h.nodes nw)
  have tx := h.hull.trans (h.nodes nw) b₀
  obtain ⟨q,q₁,q₂⟩ := fixedRestrict v₁ tx b₀ l
  rw [s₃.align _ nw] at q₁
  have more {x} (w : V.mem x (V.app Q n)) :=
    access _ (t.lands h.hull (tx _ l _ w)).1
      (a.trans _ z _ ((q₂ _ w) ▸ (q₁.1.2 _ w).1))
  obtain ⟨u,e₁,sq⟩ := elementarySection q₁ e₀ (by
    intro y w
    obtain ⟨v,m₁,r₁,_⟩ := more w
    have k := (g.member m₁ m).mp (by rw [r₁,eq,← q₂ _ w]; exact (q₁.1.2 _ w).1)
    exact ⟨_,k,(g₀ _ k).trans (r₁.trans (q₂ _ w).symm)⟩)
  have r₁ : ∀ x, V.mem x (V.app Q n) → V.app F' (V.app u x) = V.app (V.app R n) x :=
    fun _ w => (g₀ _ (e₁.1.2 _ w).1).symm.trans ((sq _ w).trans (q₂ _ w))
  refine ⟨_,_,⟨m,ty,eq,e₁,r₁⟩,?_⟩
  intro x y xy w
  obtain rfl := map_at e₁.1 xy
  obtain ⟨v,vm,k,d⟩ := more w
  have p := g.inj _ _ vm (g.tx _ m _ (e₁.1.2 _ w).1) (k.trans (r₁ _ w).symm)
  rwa [← p]

end IU13B2.Dyadic.InternalTree.Loom
