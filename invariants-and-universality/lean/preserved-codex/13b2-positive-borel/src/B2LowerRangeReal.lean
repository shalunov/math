import B2LowerRangeWhole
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

structure representedSegment (V : ZFCModel.{0}) (T g D Q π Z t : V.obj) : Prop where
  inside : V.mem Z T
  trans : V.isTrans Z
  level : V.app g Z = D
  lift : Elementary V Q Z t
  read : ∀ x, V.mem x Q → V.app g (V.app t x) = V.app π x

include s₃ kw nw mw lt ar u₁ u₂ a₀' eq names in
theorem stagePreparation.represented
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e s₁.I)) :
    ∃ Z t, representedSegment V T' g₁ (V.app D n) (V.app Q n) (V.app R n) Z t := by
  have s' := s₃.spanImage kw nw lt ar u₁ a₀' eq h v x o bw d
  have h₁ := s₃.margin h v x o bw kw nw lt ar
  have access {y} (w : V.mem y A) (z : V.mem y (V.app j (V.app D k))) :=
    s₃.placeRow kw nw mw lt ar u₁ u₂ a₀' eq names s' w z
  have b := access (s₃.member nw).1 h₁.strict
  have r := a₀'.span
  have m := (r.collapse.map.2 _ b).1
  obtain ⟨g,e₀,g₀⟩ := a₀'.data.selected.high.restrict r.returnMap m
  rw [r.read _ b] at e₀
  have tr := (s₃.full.2 _ nw).2.2
  have t₀ : V.isTrans (V.app p (V.app D n)) := by
    have w : relativeTicket V (fun _ s => V.isTrans (s 0)) := by
      apply relativeTicket.inside
      apply relativeTicket.sub
    exact (r.returnMap.read w (V.env (V.app p (V.app D n))) (fun _ => m)).mpr
      (show V.isTrans (V.app g₁ (V.app p (V.app D n))) by rw [r.read _ b]; exact tr)
  have c₀ := s₃.collapsed.copy
  have u₀ := c₀.placed
  have t := c₀.nodes _ nw
  have z₀ := (s₃.small.2 _ nw).1
  rw [u₀.read nw] at z₀
  have ty := u₀.tree.diagram.ranks _ nw
  have a := t.elementary u₀.hull (u₀.nodes nw)
  have tx := u₀.hull.trans (u₀.nodes nw) ty
  obtain ⟨q,q₁,q₂⟩ := fixedRestrict a tx ty z₀
  rw [s₃.align _ nw] at q₁
  obtain ⟨t',e₁,sq⟩ := elementarySection q₁ e₀ (by
    intro y w
    have p₁ := (t.lands u₀.hull (tx _ z₀ _ w)).1
    rw [← q₂ _ w] at p₁
    have y₁ := (q₁.1.2 _ w).1
    have a₁ := access p₁ (h₁.trans _ h₁.strict _ y₁)
    have m₁ := (r.collapse.mem _ _ a₁ b).mpr y₁
    exact ⟨_,m₁,(g₀ _ m₁).trans (r.read _ a₁)⟩)
  refine ⟨_,_,m,t₀,r.read _ b,e₁,?_⟩
  intro z l
  rw [← g₀ _ (e₁.1.2 _ l).1,sq _ l,q₂ _ l]

end IU13B2.Dyadic.InternalTree.Loom
