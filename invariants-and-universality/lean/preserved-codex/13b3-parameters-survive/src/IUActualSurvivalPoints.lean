import IUActualSurvivalInterp
import IUActualSurvivalDiagram

/-! Transferring one and the same class of good indiscernibles.
The ordinal height here is that of a transitive ground. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {θ : Ordinal.{u}} {B : ZFSet.{u}} {C D : ZFSet.{u} → Prop}

def Points (θ : Ordinal.{u}) (B : ZFSet.{u}) (C : ZFSet.{u} → Prop) : Prop :=
  (∀ x, C x → ∃ c < θ, x = c.toZFSet) ∧
  (∀ a < θ, ∃ c < θ, a < c ∧ C c.toZFSet) ∧
  ∀ c : Ordinal.{u}, C c.toZFSet →
    Elementary B (levels B c) B (levels B θ) ∧ Invariant B (levels B θ) (levels B c) C

theorem Points.mem (h : Points θ B C) (x : ZFSet.{u}) (hx : C x) : x ∈ levels B θ := by
  obtain ⟨i,t,rfl⟩ := h.1 x hx
  exact (observed.toZFSet_mem_iff _).mpr t

theorem Points.lt (h : Points θ B C) {c : Ordinal.{u}} (hc : C c.toZFSet) : c < θ :=
  (observed.toZFSet_mem_iff _).mp (h.mem _ hc)

theorem Points.cuts (h : Points θ B C) (a : Ordinal.{u}) (ha : a < θ) :
    ∃ c < θ, a < c ∧ Elementary B (levels B c) B (levels B θ) := by
  obtain ⟨c,hc,t,u⟩ := h.2.1 a ha
  exact ⟨c,hc,t,(h.2.2 c u).1⟩

def after (C : ZFSet.{u} → Prop) (a : Ordinal.{u}) (x : ZFSet.{u}) :=
  C x ∧ a.toZFSet ∈ x

theorem after_iff {a c : Ordinal.{u}} :
    after C a c.toZFSet ↔ C c.toZFSet ∧ a < c :=
  and_congr_right fun _ => Ordinal.toZFSet_mem_toZFSet_iff

theorem Invariant.shrink {X Y : ZFSet.{u}} (t : Invariant B X Y C)
    (h : ∀ z, D z → C z) : Invariant B X Y D := by
  intro k φ v w align
  refine t φ v w ⟨?_,align.2⟩
  intro i
  rcases align.1 i with f | ⟨x,y,l,r⟩
  · exact Or.inl f
  · exact Or.inr ⟨x,y,h _ l,h _ r⟩

theorem Points.after (h : Points θ B C) {a : Ordinal.{u}} (ha : a < θ) :
    Points θ B (Survival.after C a) := by
  refine ⟨fun x hx => h.1 x hx.1,?_,?_⟩
  · intro i hi
    obtain ⟨c,hc,t,u⟩ := h.2.1 _ (max_lt ha hi)
    exact ⟨c,hc,(max_lt_iff.mp t).2,after_iff.mpr ⟨u,(max_lt_iff.mp t).1⟩⟩
  · intro c hc
    obtain ⟨e,t⟩ := h.2.2 c hc.1
    exact ⟨e,Invariant.shrink t fun _ f => f.1⟩

variable (hθ : Order.IsSuccLimit θ) (inf : ω < θ) (h : Points θ B C)
  (P : InternalForcing (levels B θ)) {G : Set P.Conditions} (hg : Generic P G)

include hθ h hg in
theorem cut_ordinals {c : Ordinal.{u}} (hc : C c.toZFSet)
    (cp : P.carrier ∈ levels B c) (co : P.orderCode ∈ levels B c)
    (a : Ordinal.{u}) :
    a.toZFSet ∈ extension (restrict P (observed.transitive B c) cp co) G ↔ a < c := by
  have e := (h.2.2 c hc).1
  have u := cut_subset_extension P (groundSchemes observed B hθ h.cuts)
    hg (observed.transitive B c) cp co e
  refine ⟨fun t => ?_,fun t => u ((observed.toZFSet_mem_iff B).mpr t)⟩
  have l := (ZFSet.rank_lt_of_mem t).trans_le (rank_extension_le _ _)
  rwa [Ordinal.rank_toZFSet,observed.rank_eq] at l

include hθ inf h hg in
theorem at_point {R : ZFSet.{u}} (hn : HereditaryName P R)
    {c : Ordinal.{u}} (hc : C c.toZFSet)
    (cp : P.carrier ∈ levels B c) (co : P.orderCode ∈ levels B c) (cr : R ∈ levels B c) :
    Elementary (val P G R) (levels (val P G R) c) (val P G R) (levels (val P G R) θ) ∧
    Invariant (val P G R) (levels (val P G R) θ) (levels (val P G R) c) C := by
  obtain ⟨e,t⟩ := h.2.2 c hc
  let S := groundSchemes observed B hθ h.cuts
  let tr := observed.transitive B c
  obtain ⟨_,ha,el⟩ := lift_named P S hg tr cp co cr hn e
  let W := genericWorld observed B hθ inf h.cuts P hg (e.choose cr)
  have ord := cut_ordinals hθ h P hg hc cp co
  have trans : (extension (restrict P tr cp co) G).IsTransitive :=
    fun _ hz _ hx => extension_transitive _ _ hz hx
  exact ⟨interpret_cut W ord trans el ha,interpret_tail W ord trans el ha
    (extension_tail (W := groundArena observed B hθ) P S hg tr cp co cr e h.mem t)⟩

include hθ inf h hg in
theorem preserved_points {R : ZFSet.{u}} (hR : R ∈ levels B θ) (hn : HereditaryName P R)
    (bound : Ordinal.{u}) (hb : bound < θ) :
    ∃ a < θ, bound ≤ a ∧ Points θ (val P G R) (after C a) := by
  obtain ⟨c,hc,hp,par,_⟩ := parameters_below observed B hθ h.cuts
    ⟨_,P.carrier_mem⟩ ![⟨_,P.order_mem⟩,⟨_,hR⟩]
  have ha := max_lt hb hc
  have hx := h.after ha
  refine ⟨_,ha,le_max_left _ _,hx.1,hx.2.1,?_⟩
  intro i hi
  have up := observed.monotone B (le_trans (le_max_right _ _) (after_iff.mp hi).2.le)
  obtain ⟨e,t⟩ := at_point hθ inf h P hg hn hi.1 (up hp) (up (par 0)) (up (par 1))
  exact ⟨e,Invariant.shrink t fun _ f => f.1⟩

end IU.CardinalFoundation.Survival
