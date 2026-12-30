import B2ShiftSignedTests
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

/-- The same copy on the included old edge. All old representatives
    even at nonstandard arities are retained. No new ambient function
    is asserted to be an old representative. -/
theorem highCopy.included (e : Inclusion V N₀)
    {a : localMove V δ W H κ ℓ θ R Y j (V.app W η)}
    {w : localMove V δ W Z' κ' ℓ' θ' R' Y' σ (V.app W η)}
    {b : localMove V δ W H κ ℓ θ R Y j w.T}
    (c : highCopy a w b τ) (ed : V.mem η δ) (ke : V.mem κ' η) (lk : V.mem ℓ κ') :
    ∃ r, Elementary N₀ (e.j (V.app W η)) (e.j w.T) (e.j w.f) ∧
      Elementary N₀ (e.j (V.app W η)) (e.j (V.app σ (V.app W η))) (e.j r) ∧
      Elementary N₀ (e.j a.T) (e.j b.T) (e.j τ) ∧
      N₀.mem (N₀.app (e.j w.f) (e.j κ')) (N₀.app (e.j r) (e.j κ')) ∧
      N₀.app (e.j r) (e.j a.E₁) = e.j b.E₁ ∧ N₀.app (e.j r) (e.j a.E₂) = e.j b.E₂ ∧
      (∀ x, N₀.mem x (e.j ℓ) → N₀.app (e.j τ) x = N₀.app (e.j r) x) ∧
      (∀ x, N₀.mem x (e.j (V.app W η)) →
        N₀.app (e.j τ) (N₀.app (e.j a.f) x) = N₀.app (e.j b.f) (N₀.app (e.j w.f) x)) ∧
      ∀ g s, N₀.mem (N₀.ordered g s) (e.j a.W₀) →
        N₀.mem (N₀.ordered (N₀.app (e.j w.f) g) (N₀.app (e.j r) s)) (e.j b.W₀) ∧
        N₀.app (e.j τ) (N₀.app (e.j a.q) (N₀.ordered g s)) =
          N₀.app (e.j b.q) (N₀.ordered (N₀.app (e.j w.f) g) (N₀.app (e.j r) s)) := by
  obtain ⟨r,el,_,ne,_,eq₁,eq₂,supp,z⟩ := c.charts ed ke lk
  have h := w.issuer
  have big : Inaccessible V κ' := w.issue.inaccessible
  obtain ⟨D,v⟩ := h.v.restrict h.h.1.1 h.kδ
  obtain ⟨_,i,t,u⟩ := a.lowTables v big lk
  have inc := h.v.mono h.h.1.1 (below_top ed) ke
  rw [← h.v.agree v h.h.1.1 (below_top h.kδ) (at_top _ _)] at i t u
  have k := h.v.ordinals h.h.1.1 (below_top ed) _ ke
  refine ⟨r,actual_inclusion_elementary e w.step,actual_inclusion_elementary e el,
    actual_inclusion_elementary e z.elementary,?_,?_,?_,?_,?_,?_⟩
  · rw [lift_app e w.step.1 k,lift_app e el.1 k]
    exact (e.mem _ _).mpr ne
  · rw [lift_app e el.1 (inc _ t),eq₁]
  · rw [lift_app e el.1 (inc _ u),eq₂]
  · intro x m
    obtain ⟨y,l,rfl⟩ := (e.members _ _).mp m
    have l₀ := (ord_mem h.h.1.1 ed).1 _ ke _ ((ord_mem h.h.1.1 h.kδ).1 _ lk _ l)
    have ya := h.v.ordinals h.h.1.1 (below_top ed) _ l₀
    rw [lift_app e z.elementary.1 (supp _ l).1,lift_app e el.1 ya,(supp _ l).2.2]
  · intro x m
    obtain ⟨y,ya,rfl⟩ := (e.members _ _).mp m
    rw [lift_app e a.step.1 ya,lift_app e w.step.1 ya,
      lift_app e z.elementary.1 (a.step.1.2 _ ya).1,
      lift_app e b.step.1 (w.step.1.2 _ ya).1,z.square _ ya]
  intro g s rep
  obtain ⟨g₀,s₀,rfl,rfl,old⟩ := actual_inclusion_graph_entry e (H := a.W₀) rep
  obtain ⟨ga,si,pr,val⟩ := z.reps _ _ old
  rw [lift_app e w.step.1 ga,lift_app e el.1 (a.before _ (inc _ i) _ si),← e.ordered,← e.ordered]
  refine ⟨(e.mem _ _).mpr pr,?_⟩
  rw [lift_app e a.edge.map old,lift_app e b.edge.map pr,
    lift_app e z.elementary.1 (a.edge.map.2 _ old).1,val]

end IU13B2.Dyadic.InternalTree.Loom
