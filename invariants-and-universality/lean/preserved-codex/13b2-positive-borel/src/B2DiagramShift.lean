import B2DiagramRequest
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


theorem frameCopy.fixedTarget (c : frameCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (e : Elementary V X Y b) (tx : V.isTrans X) (ty : V.isTrans Y)
    (qx : V.mem (V.app L V.empty) X)
    (dx : V.mem D X)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x) :
    fixedRoom V Y V.omega V.empty (V.app f I) E (V.app f J)
      (V.app b π) (V.app b (V.app L V.empty)) (V.app b D) ∧
    V.mem π X ∧ (∀ x, V.mem x (V.app (V.app f L) V.empty) → V.app b x = x) := by
  have w := V.laws.infinity.1.1
  have tq := c.placed.tree.diagram.ranks _ w
  have h := c.placed.hull.c
  obtain ⟨ρ,m,o⟩ := c.enumerateCollapse
  obtain ⟨s,z,ex,eq⟩ := l.liftFixed e tx ty q tq qx h.transitive h.count m o
  have lt := (l.2 _ w).1
  have wx := tx _ qx _ q.omega
  have px := tx _ qx _ (q.small.map (chartCount.subset h.count lt)
    (fun _ r => (q.small.contains h.transitive h.count).1 _ (lt _ r))
    c.rootMap.1 (fun _ u => u))
  have i := (h.maps.1.2 _ c.placed.order).1
  have a := (h.maps.1.2 _ c.placed.arrows).1
  have d : fixedRoom V X V.omega V.empty (V.app f I) E (V.app f J) π (V.app L V.empty) D :=
    fun x _ => tree x
  have im := d.image e tx ty wx (tx _ wx _ w) (s _ i) ex (s _ a) px qx dx
  have nat := actual_selected_omega_fixed e tx ty wx
  rw [nat.1,nat.2 _ w,z _ i,eq,z _ a] at im
  exact ⟨im,px,fun _ u => z _ (lt _ u)⟩

theorem chartRoster.frameShiftedMember (r : chartRoster V L I J f E π R W)
    (c : frameCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (kw : V.mem k V.omega) (j₁ : StageArrow V J V.empty k j)
    (e : Elementary V X Y b) (tx : V.isTrans X) (ty : V.isTrans Y)
    (qx : V.mem (V.app L V.empty) X)
    (target : V.app b (V.app L V.empty) = V.app L k)
    (restrict : ∀ i, V.mem i (V.app L V.empty) → V.app b i = V.app j i)
    (dx : V.mem D X)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x) :
    V.mem (V.app W k) (V.app b D) := by
  obtain ⟨h,px,z⟩ := c.fixedTarget l q e tx ty qx dx tree
  have y := (e.1.2 _ qx).1
  rw [target] at h y
  apply (h _ (ty _ y _ (r.frameMembers c l q kw))).mpr
  obtain ⟨_,_,_,_,j',ρ,Q,_,_,_,_,j₂,p,u,_,v,_⟩ := r.2 _ kw
  have d := c.placed.tree
  have w := V.laws.infinity.1.1
  have a := d.diagram.admissible _ _ _ w kw (d.root _ kw) j₁
  rw [← d.diagram.unique _ _ _ _ j₁ j₂] at p
  rw [← map_at d.levels u] at v
  apply fixedOnPairs v
  intro i y r₁
  obtain ⟨t,z₁,z₂⟩ := (p i y).mp r₁
  have t' := pair_domain c.rootMap.1 z₁
  have b₁ := e.atPair tx ty px z₁
  rw [z _ t'.1,restrict _ t'.2,map_at a.1 z₂] at b₁
  exact b₁

theorem fixedOver.frameAtNode {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : frameCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    (kw : V.mem k V.omega) (a : StageArrow V J' V.empty k b) :
    V.mem (V.app W k) (V.app b D) ∧
    fixedMeasure V (V.app L' k) (V.app b D) (V.app b Z) (V.app b θ) (V.app b μ) ∧
    V.mem (V.app (V.app b μ) (V.app W k)) (V.app L' k) ∧
    V.Ordinal (V.app (V.app b μ) (V.app W k)) := by
  have z := V.laws.infinity.1.1
  have u := c.placed.tree.root k kw
  obtain ⟨j,j₁⟩ := c.placed.tree.diagram.arrow _ _ z kw u
  obtain ⟨s,g⟩ := d.acts _ _ _ _ z kw u j₁ a
  have h := d.outer.admissible _ _ _ z kw u a
  have x := d.outer.ranks _ z
  have y := d.outer.ranks _ kw
  have w := r.frameShiftedMember c l q kw j₁ h x y d.start s g m.nodes tree
  have f := m.shift h x y
  have p := (f.rank.2 _ w).1
  exact ⟨w,f,y _ f.height _ p,ord_mem f.ordinal p⟩


end IU13B2.Dyadic.InternalTree.Loom
