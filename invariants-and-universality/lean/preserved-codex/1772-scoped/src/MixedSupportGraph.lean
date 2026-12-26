import MixedSupport
import IUPrintedSmallForcing1771

/-! # Graphs, lists and actual named embeddings across a distributive tail

Here the only distributivity input concerns individual rows of events.
No transfer for graph data or their covering number is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u

namespace MixedSupport
open Set Order Cardinal EastonGround EastonBV EastonBV.Name

variable {P Q V J : Type u} [Preorder P] [Preorder Q]

local notation "G" S => BooleanSimpleGraph (PosetRO S) V
local notation "N" S => Name (PosetRO S)

theorem meet_of_forces {a b : PosetRO P} {p : P}
    (h : ∀ t ≤ p, condition t ≤ a ↔ condition t ≤ b) :
    condition p ⊓ a = condition p ⊓ b := by
  have aux (A B : PosetRO P) (H : ∀ t ≤ p, condition t ≤ A → condition t ≤ B) :
      condition p ⊓ A ≤ B := by
    intro s hs
    obtain ⟨hs₁,hs₂⟩ := (roSet_inf _ _ _).1 hs
    apply (regularize_roSet B s).1
    intro r hr
    obtain ⟨t,ht,htp⟩ := (lower_mem_double (principalDown P p) s).1 hs₁ r hr
    exact ⟨t,ht,(condition_le_iff _ _).1
      (H t htp ((condition_le_iff _ _).2 (A.val.lower (ht.trans hr) hs₂)))⟩
  exact le_antisymm (le_inf inf_le_left (aux a b fun t ht => (h t ht).1))
    (le_inf inf_le_left (aux b a fun t ht => (h t ht).2))

theorem meet_shrink {a b c d : PosetRO P} (hle : d ≤ c) (h : c ⊓ a = c ⊓ b) :
    d ⊓ a = d ⊓ b := by
  have ha := congrArg (fun x => d ⊓ x) h
  simpa only [← inf_assoc,inf_eq_left.2 hle] using ha

namespace Projection
variable (π : Projection P Q)

def graph (F : G Q) : G P where
  bit x y := π.pull (F.bit x y)
  symm x y := congrArg π.pull (F.symm x y)
  loopless x := by rw [F.loopless,π.pull_bot]

theorem name_graph (F : G Q) (L : V → PSet.{u}) :
    π.name (F.readGraph L) = (π.graph F).readGraph L :=
  π.name_graphMatrix _ _

theorem name_empty : π.name empty = empty := by
  rw [← check_empty,name_check,check_empty]

theorem name_insert (x y : N Q) :
    π.name (insertTop x y) = insertTop (π.name x) (π.name y) := by
  cases y with
  | sup I f w =>
    simp only [insertTop,name,idx,item,weight]
    congr 1 <;> funext i <;> cases i <;> rfl

theorem name_pair (x y : N Q) :
    π.name (pair x y) = pair (π.name x) (π.name y) := by
  simp only [pair,name_insert,name_empty]

theorem embedding_iff (L : V → PSet.{u}) (p : P) (F H : G Q) (Z : V → N Q) :
    LocalNamedEmbedding L p (π.graph F) (π.graph H) (fun x => π.name (Z x)) ↔
      LocalNamedEmbedding L (π.read p) F H Z := by
  rw [localNamedEmbedding_iff_truth,localNamedEmbedding_iff_truth,← π.read_condition]
  simp only [namedEmbeddingValue,pull_inf,pull_iInf,pull_himp,pull_compl,
    ← name_beq,← name_mem,name_pair,name_graph,name_check]
  rfl

/-- Local capture for arbitrary event arrays of one given shape. -/
def Captures (X : Type u) : Prop :=
  ∀ (g : X → PosetRO P) (p : P),
    ∃ q ≤ p, ∃ h : X → PosetRO Q, ∀ x, ∀ t ≤ q,
      condition t ≤ g x ↔ condition t ≤ π.pull (h x)

private def symmetrize (g : V → V → PosetRO Q) : G Q := by
  classical
  refine ⟨fun x y => if x = y then ⊥ else g x y ⊓ g y x,?_,fun _ => ite_eq_left rfl⟩
  intro x y
  by_cases eq : x = y
  · subst y; rfl
  · rw [ite_eq_right eq,ite_eq_right (Ne.symm eq),inf_comm]

private theorem graph_of_frozen (p : P) (F : G P) (g : V → V → PosetRO Q)
    (h : ∀ x y, ∀ t ≤ p, condition t ≤ F.bit x y ↔ condition t ≤ π.pull (g x y)) (x y : V) :
    condition p ⊓ F.bit x y = condition p ⊓ (π.graph (symmetrize g)).bit x y := by
  classical
  change _ = condition p ⊓ π.pull (if x = y then ⊥ else g x y ⊓ g y x)
  by_cases hxy : x = y
  · subst y
    rw [ite_eq_left rfl,F.loopless,π.pull_bot]
  · rw [ite_eq_right hxy,π.pull_inf,← contextMeet (meet_of_forces (h x y)) (meet_of_forces (h y x)),
      F.symm y x,inf_idem]

theorem freeze_graph (hcap : π.Captures (V × V)) (p : P) (F : G P) :
    ∃ q ≤ p, ∃ H : G Q, ∀ x y,
      condition q ⊓ F.bit x y = condition q ⊓ (π.graph H).bit x y := by
  obtain ⟨q,hq,g,hg⟩ := hcap (fun z => F.bit z.1 z.2) p
  exact ⟨q,hq,symmetrize (fun x y => g (x,y)),
    π.graph_of_frozen q F _ (fun x y => hg (x,y))⟩

theorem freeze_list (hcap : π.Captures (J × V × V)) (p : P) (F : J → G P) :
    ∃ q ≤ p, ∃ H : J → G Q, ∀ j x y,
      condition q ⊓ (F j).bit x y = condition q ⊓ (π.graph (H j)).bit x y := by
  obtain ⟨q,hq,g,hg⟩ := hcap (fun z => (F z.1).bit z.2.1 z.2.2) p
  exact ⟨q,hq,fun j => symmetrize (fun x y => g (j,x,y)),
    fun j => π.graph_of_frozen q (F j) _ (fun x y => hg (j,x,y))⟩

/-- Capture all values of an ordinal-valued vertex assignment using the
original equalities to checked vertices. Only the region below the given
condition is relevant. The captured function can still be nonconstant
in the head forcing. -/
theorem freeze_assignment (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hcap : π.Captures (V × V)) (p : P) (Z : V → N P)
    (hZ : ∀ x, condition p ≤ mem (Z x) (check (ProofRoster V L))) :
    ∃ q ≤ p, ∃ W : V → N Q, ∀ x, condition q ≤ beq (Z x) (π.name (W x)) := by
  classical
  obtain ⟨q,hq,g,hg⟩ := hcap (fun z => beq (Z z.1) (check (L z.2))) p
  let C (x y : V) := condition (π.read q) ⊓ g (x,y)
  have eq (x y : V) : condition q ⊓ beq (Z x) (check (L y)) = condition q ⊓ π.pull (C x y) := by
    rw [show C x y = _ from rfl,π.pull_inf,← inf_assoc,
      inf_eq_left.2 ((π.read_condition _ _).2 le_rfl)]
    exact meet_of_forces (hg (x,y))
  have dis (x y z : V) (hne : y ≠ z) : Disjoint (C x y) (C x z) := by
    apply disjoint_iff_inf_le.2
    let b := g (x,y) ⊓ g (x,z)
    have hh : condition q ⊓ π.pull b ≤ beq (check (L y)) (check (L z)) := by
      unfold b
      rw [π.pull_inf,← contextMeet (meet_of_forces (hg (x,y))) (meet_of_forces (hg (x,z)))]
      exact inf_le_right.trans (by rw [beq_symm (Z x) (check (L y))]; exact beq_trans _ _ _)
    rw [check_beq,ite_eq_right (fun h => hne (hL _ _ h))] at hh
    have hc : condition (π.read q) ≤ bᶜ := (π.read_condition q bᶜ).1 (by
      rw [π.pull_compl]
      exact le_compl_iff_disjoint_right.2 (disjoint_iff_inf_le.2 hh))
    exact (le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))).trans
        (disjoint_iff_inf_le.1 (le_compl_iff_disjoint_right.1 hc))
  let W := fun x => mix (C x) (fun y => check (L y))
  refine ⟨q,hq,W,?_⟩
  intro x
  have hh : condition q ≤ ⨆ y, beq (Z x) (check (L y)) := by
    have h := (condition_mono hq).trans (hZ x)
    simpa only [ProofRoster,check,mem,weight,idx,item,top_inf_eq] using h
  have hc : condition q ≤ condition q ⊓ ⨆ y, beq (Z x) (check (L y)) := le_inf le_rfl hh
  rw [inf_iSup_eq] at hc
  refine hc.trans (iSup_le fun y => ?_)
  have hm : C x y ≤ beq (W x) (check (L y)) :=
    mix_at (C x) (fun z => check (L z)) (dis x) y
  have ht := π.pull_le_pull.2 hm
  rw [← π.name_beq,π.name_check,beq_symm] at ht
  exact (le_inf inf_le_right (((eq x y).le.trans inf_le_right).trans ht)).trans (beq_trans _ _ _)

end Projection

theorem change_embedding {L : V → PSet.{u}} {p s : P} {F H F' H' : G P}
    {Z W : V → N P}
    (h : LocalNamedEmbedding L p F H Z) (hs : s ≤ p)
    (hF : ∀ x y, condition s ⊓ F.bit x y = condition s ⊓ F'.bit x y)
    (hH : ∀ x y, condition s ⊓ H.bit x y = condition s ⊓ H'.bit x y)
    (hZ : ∀ x, condition s ≤ beq (Z x) (W x)) :
    LocalNamedEmbedding L s F' H' W := by
  obtain ⟨hv,hi,he⟩ := h
  have hW (x : V) : condition s ≤ beq (W x) (Z x) := (hZ x).trans_eq (beq_symm _ _)
  have hGraphs : condition s ≤ beq (H.readGraph L) (H'.readGraph L) :=
    maskedWeightedRoster_context _ _ _ _ (fun z => hH z.1 z.2)
  refine ⟨fun x => (le_inf (hZ x) ((condition_mono hs).trans (hv x))).trans
      (mem_congr_item _ _ _),?_,?_⟩
  · intro x y hxy
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    have ht : condition s ⊓ beq (W x) (W y) ≤ beq (Z x) (Z y) :=
      (le_inf ((le_inf (inf_le_left.trans (hZ x)) inf_le_right).trans (beq_trans _ _ _))
        (inf_le_left.trans (hW y))).trans (beq_trans _ _ _)
    exact (le_inf ht (inf_le_left.trans ((condition_mono hs).trans (hi x y hxy)))).trans
      inf_compl_eq_bot.le
  intro x y
  rw [← hF,meet_shrink (condition_mono hs) (he x y)]
  have changeMem (A B a b : N P) (hAB : condition s ≤ beq A B)
      (hab : condition s ≤ beq a b) :
      condition s ⊓ mem a A ≤ condition s ⊓ mem b B := by
    rw [beq_iff] at hAB
    exact le_inf inf_le_left
      ((le_inf inf_le_left
        ((le_inf (inf_le_left.trans hab) inf_le_right).trans (mem_congr_item _ _ _))).trans
        (mem_congr_set (hAB.trans inf_le_left)))
  exact le_antisymm (changeMem _ _ _ _ hGraphs (pair_congr (hZ x) (hZ y)))
    (changeMem _ _ _ _ (hGraphs.trans_eq (beq_symm _ _)) (pair_congr (hW x) (hW y)))

/-- Pasting a dense set of actual lists gives one list below the
original condition. This works for arbitrary ground index sets. -/
theorem below_of_dense {L : V → PSet.{u}} {p₀ : P}
    (h : ∀ p ≤ p₀, ∃ q ≤ p, BelowBooleanCover L J q) :
    BelowBooleanCover L J p₀ := by
  classical
  let A := {q : P | q ≤ p₀ ∧ BelowBooleanCover L J q}
  have ha : condition p₀ ≤ ⨆ a : A, condition a.val := by
    rw [condition_le_iff,roSet_iSup]
    intro p hp
    obtain ⟨q,hq,hcov⟩ := h p hp
    exact ⟨q,hq,⟨q,hq.trans hp,hcov⟩,(condition_le_iff _ _).1 le_rfl⟩
  obtain ⟨q₀,hq₀,hcov⟩ := h p₀ le_rfl
  let a₀ : A := ⟨q₀,hq₀,hcov⟩
  let U (a : A) := condition a.val ⊔ (condition p₀)ᶜ
  have hu : (⨆ a, U a) = ⊤ := by
    apply top_unique
    rw [← (sup_compl_eq_top : condition p₀ ⊔ (condition p₀)ᶜ = ⊤)]
    exact sup_le (ha.trans (iSup_mono fun _ => le_sup_left)) (le_sup_right.trans (le_iSup U a₀))
  obtain ⟨D,htot,hD,hdis⟩ := arbitrary_cover_partition U hu
  have hA (a : A) := a.property.2
  unfold BelowBooleanCover at hA
  choose F hF using hA
  let H (j : J) : G P :=
    ⟨fun x y => ⨆ a, D a ⊓ (F a j).bit x y,
      fun x y => iSup_congr (fun a => by rw [(F a j).symm]),
      fun x => by simp only [BooleanSimpleGraph.loopless,inf_bot_eq,iSup_bot]⟩
  refine ⟨H,?_⟩
  intro K p hp
  obtain ⟨r,hr,a,hra⟩ := condition_choose (show condition p ≤ ⨆ a, D a from le_top.trans_eq htot.symm)
  have hle : condition r ≤ condition a.val := by
    have hle : condition r ≤ condition p₀ ⊓ (condition a.val ⊔ (condition p₀)ᶜ) :=
      le_inf (condition_mono (hr.trans hp)) (hra.trans (hD a))
    rw [inf_sup_left,inf_compl_eq_bot,sup_bot_eq] at hle
    exact hle.trans inf_le_right
  obtain ⟨s,hs,hsa⟩ := (lower_mem_double (principalDown P a.val) r).1
    ((condition_le_iff r (condition a.val)).1 hle) r le_rfl
  obtain ⟨t,ht,j,Z,hZ⟩ := hF a K s hsa
  have htd := (condition_mono (ht.trans hs)).trans hra
  refine ⟨t,ht.trans (hs.trans hr),j,Z,
    change_embedding hZ le_rfl (fun _ _ => rfl) ?_ (fun _ => by rw [beq_refl]; exact le_top)⟩
  intro x y
  change condition t ⊓ (F a j).bit x y = condition t ⊓ ⨆ b, D b ⊓ (F b j).bit x y
  rw [inf_iSup_eq]
  apply le_antisymm
  · exact le_iSup_of_le a (le_inf inf_le_left (le_inf (inf_le_left.trans htd) inf_le_right))
  apply iSup_le
  intro b
  by_cases he : a = b
  · subst b
    exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
  · exact (le_inf (inf_le_left.trans htd) (inf_le_right.trans inf_le_left)).trans
      ((disjoint_iff_inf_le.1 (hdis a b he)).trans bot_le)

namespace Projection
variable (π : Projection P Q)

theorem cover_ascent (L : V → PSet.{u}) (hcap : π.Captures (V × V)) (p₀ : P)
    (h : BelowBooleanCover L J (π.read p₀)) : BelowBooleanCover L J p₀ := by
  obtain ⟨H,hH⟩ := h
  refine ⟨fun j => π.graph (H j),?_⟩
  intro F p hp
  obtain ⟨q,hq,F',hF⟩ := π.freeze_graph hcap p F
  obtain ⟨r,hr,j,Z,hZ⟩ := hH F' (π.read q) (π.mono (hq.trans hp))
  obtain ⟨s,hs,hsr⟩ := π.lift q r hr
  have ht := (π.embedding_iff L s F' (H j) Z).2 (by rw [hsr]; exact hZ)
  exact ⟨s,hs.trans hq,j,_,change_embedding ht le_rfl
    (fun x y => (meet_shrink (condition_mono hs) (hF x y)).symm)
    (fun _ _ => rfl) (fun _ => by rw [beq_refl]; exact le_top)⟩

theorem cover_descent (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hcap : π.Captures (V × V)) (hlist : π.Captures (J × V × V)) (p₀ : P)
    (h : BelowBooleanCover L J p₀) : BelowBooleanCover L J (π.read p₀) := by
  obtain ⟨H,hH⟩ := h
  apply below_of_dense
  intro a ha
  obtain ⟨p,hp,hpa⟩ := π.lift p₀ a ha
  obtain ⟨q,hq,H',hH'⟩ := π.freeze_list hlist p H
  refine ⟨π.read q,(π.mono hq).trans_eq hpa,H',?_⟩
  intro F b hb
  obtain ⟨r,hr,hrb⟩ := π.lift q b hb
  obtain ⟨s,hs,j,Z,hZ⟩ := hH (π.graph F) r (hr.trans (hq.trans hp))
  obtain ⟨t,ht,W,hW⟩ := π.freeze_assignment L hL hcap s Z hZ.1
  refine ⟨π.read t,(π.mono (ht.trans hs)).trans_eq hrb,j,W,
    (π.embedding_iff L t F (H' j) W).1 ?_⟩
  exact change_embedding hZ ht (fun _ _ => rfl)
    (fun x y => meet_shrink (condition_mono (ht.trans (hs.trans hr))) (hH' j x y)) hW

theorem cover_iff (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hcap : π.Captures (V × V)) (hlist : π.Captures (J × V × V)) (p₀ : P) :
    BelowBooleanCover L J p₀ ↔ BelowBooleanCover L J (π.read p₀) :=
  ⟨π.cover_descent L hL hcap hlist p₀,π.cover_ascent L hcap p₀⟩

end Projection
end MixedSupport
