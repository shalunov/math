import B2DiagramPlacement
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


/-- Simultaneous enumeration and the actual attempts, allowing an
arbitrary elementary diagram including predecessor-restricted arrows. -/
theorem frameCopy.nonempty (c : frameCopy V L I J U F P A T f π R)
    (u : ∃ x, V.mem x (V.app L V.empty)) (nw : V.mem n V.omega) :
    ∃ x, V.mem x (V.app (V.app f L) n) := by
  have h := c.placed
  have t := h.tree
  have z := V.laws.infinity.1.1
  obtain ⟨g,q⟩ := t.diagram.arrow _ _ z nw (t.root _ nw)
  obtain ⟨x,m⟩ := u
  have r := (t.diagram.admissible _ _ _ z nw (t.root _ nw) q).1
  have s := h.nodes nw
  rw [h.read nw]
  have a := (r.2 _ m).1
  by_contra v
  have zero := h.hull.nats _ z
  have eq : V.app f (V.app L n) = V.empty := V.laws.ext _ _ (fun b =>
    ⟨fun w => (v ⟨_,w⟩).elim,fun w => (V.laws.empty_spec b w).elim⟩)
  have j := h.hull.c.injective _ _ s zero (eq.trans (h.hull.c.digit z).symm)
  rw [j] at a
  exact V.laws.empty_spec _ a

theorem frameCopy.enumerations (c : frameCopy V L I J U F P A T f π R)
    (u : ∃ x, V.mem x (V.app L V.empty)) :
    ∃ E, chartEnum V (V.app f L) T E := by
  have v := c.placed.hull.c
  have b i (w : V.mem i V.omega) : V.sub (V.app (V.app f L) i) T := by
    rw [c.placed.read w]
    exact v.transitive _ (v.maps.1.2 _ (c.placed.nodes w)).1
  obtain ⟨W,w⟩ := V.map_space V.omega T
  obtain ⟨D,d⟩ := V.relate V.omega W (push (V.app f L) (V.env V.omega))
    (fun s => ∃ X, V.atPair (s 2) (s 0) X ∧ V.Map (s 1) (s 3) X ∧
      ∀ x, V.mem x X → ∃ k, V.atPair (s 1) k x) (by sets16410)
  change V.Rel V.omega W D (fun i e => ∃ X, V.atPair (V.app f L) i X ∧ V.Map e V.omega X ∧
      ∀ x, V.mem x X → ∃ k, V.atPair e k x) at d
  have l := (c.placed.hull.naturals c.placed.stages c.placed.values c.placed.tree.levels).1
  obtain ⟨E,m,y⟩ := select d (by
    intro i z
    obtain ⟨e,h,o⟩ := V.onto_of_small (c.elementary z).1 (c.nonempty u z)
    refine ⟨e,(w _).mpr ⟨h.1,fun _ a => ⟨b _ z _ (h.2 _ a).1,(h.2 _ a).2⟩⟩,
      _,(l.2 _ z).2,h,?_⟩
    intro x r
    obtain ⟨k,t,rfl⟩ := o _ r
    exact ⟨_,(h.2 _ t).2⟩)
  refine ⟨E,⟨_,m⟩,?_⟩
  intro i z
  obtain ⟨X,r,h,t⟩ := y i z
  rw [← map_at l r] at h t
  refine ⟨b _ z,h,?_⟩
  intro x r₁
  obtain ⟨k,g⟩ := t x r₁
  exact ⟨_,(pair_domain h g).1,map_at h g⟩

theorem frameCopy.rootMap (c : frameCopy V L I J U F P A T f π R) :
    Elementary V (V.app (V.app f L) V.empty) (V.app L V.empty) π := by
  rw [← c.family.start]
  exact (c.elementary V.laws.infinity.1.1).2

theorem frameCopy.attempts (c : frameCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) :
    ∃ D Z, (∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty (V.app f I) E
      (V.app f J) π (V.app L V.empty) x) ∧
      (∀ x y, V.atPair Z x y ↔ V.mem x D ∧ V.mem y D ∧ ActualAttemptExtends V x y) ∧
      (OriginalGoodAttemptLimit V (V.app f L) (V.app f I) π (V.app L V.empty) ∨
        ∃ θ r, V.Ordinal θ ∧ V.Map r D θ ∧
          ∀ x y, V.mem x D → V.mem y D → V.atPair Z x y → V.mem (V.app r x) (V.app r y)) :=
  actual_attempt_tree_dichotomy c.placed.diag
    (c.placed.hull.forward c.placed.order c.placed.tree.forward)
    (c.placed.hull.naturals c.placed.stages c.placed.values c.placed.tree.levels).1
    e.total e.unique e.index (fun i z => (e.2 i z).1)

end IU13B2.Dyadic.InternalTree.Loom
