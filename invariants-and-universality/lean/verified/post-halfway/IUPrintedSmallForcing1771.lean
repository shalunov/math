import ActualSecondSignedDTwo
import Mathlib.Combinatorics.SimpleGraph.Maps

set_option autoImplicit false
set_option warningAsError true

universe u
namespace EastonBV
open Order Set Ordinal
open Name

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The full Boolean value of a bounded existential: the bound is a
set-name, and the quantified variable runs over all actual names. -/
def allNameSome (A : Name B) (R : Name B → B) : B :=
  ⨆ x : Name B, mem x A ⊓ R x

/-- The full Boolean value of a bounded universal. -/
def allNameAll (A : Name B) (R : Name B → B) : B :=
  ⨅ x : Name B, mem x A ⇨ R x

theorem checkedRoster_mem (a : Ordinal.{u}) (x : Name B) :
    mem x (check (ordPreset a)) = ⨆ i : a.ToType, beq x (check (ordLabel a i)) := by
  rw [check_ordPreset]
  simp only [mem,idx,item,weight,top_inf_eq]

theorem checkedRoster_mem_at (a : Ordinal.{u}) (i : a.ToType) :
    mem (check (ordLabel a i) : Name B) (check (ordPreset a)) = ⊤ := by
  rw [checkedRoster_mem]
  exact top_unique (le_iSup_of_le i (by rw [beq_refl]))

theorem allNameSome_checkOrdinal (a : Ordinal.{u}) (R : Name B → B)
    (hR : ∀ x y, beq x y ⊓ R x ≤ R y) :
    allNameSome (check (ordPreset a)) R = ⨆ i : a.ToType, R (check (ordLabel a i)) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    rw [checkedRoster_mem,iSup_inf_eq]
    exact iSup_le (fun i => (hR x (check (ordLabel a i))).trans (le_iSup (fun j : a.ToType => R (check (ordLabel a j))) i))
  · apply iSup_le
    intro i
    apply le_iSup_of_le (check (ordLabel a i))
    rw [checkedRoster_mem_at,top_inf_eq]

theorem allNameAll_checkOrdinal (a : Ordinal.{u}) (R : Name B → B)
    (hR : ∀ x y, beq x y ⊓ R x ≤ R y) :
    allNameAll (check (ordPreset a)) R = ⨅ i : a.ToType, R (check (ordLabel a i)) := by
  apply compl_injective
  simp only [allNameAll,compl_iInf,compl_himp,_root_.sdiff_eq]
  exact allNameSome_checkOrdinal a (fun w => (R w)ᶜ) (predicate_compl hR)

private theorem graph_second_congr (F i : Name B) :
    ∀ a b, beq a b ⊓ mem (pair i a) F ≤ mem (pair i b) F := by
  intro a b
  have e : beq a b ≤ beq i i := by rw [beq_refl]; exact le_top
  exact (inf_le_inf_right _ (pair_congr e le_rfl)).trans (mem_congr_item _ _ _)

private theorem graph_above_congr (F i a : Name B) :
    ∀ b c, beq b c ⊓ (mem a b ⊓ mem (pair i b) F) ≤ mem a c ⊓ mem (pair i c) F := by
  apply predicate_inf _ (graph_second_congr F i)
  intro b c
  have h : beq b c ≤ sub b c := by rw [beq_iff]; exact inf_le_left
  exact (inf_le_inf_right _ h).trans (mem_congr_set (z := a) (le_refl (sub b c)))

private theorem some_of_predicate_congr (A : Name B) (R : Name B → Name B → B)
    (hR : ∀ a b v, beq a b ⊓ R a v ≤ R b v) :
    ∀ a b, beq a b ⊓ allNameSome A (R a) ≤ allNameSome A (R b) := by
  intro a b
  unfold allNameSome
  rw [inf_iSup_eq]
  apply iSup_le
  intro v
  apply le_iSup_of_le v
  exact le_inf (inf_le_right.trans inf_le_left)
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hR a b v))

noncomputable def checkedGraphRead (d a : Ordinal.{u}) (G : Name B)
    (i : d.ToType) (j : a.ToType) : B :=
  mem (pair (check (ordLabel d i)) (check (ordLabel a j))) G

/-- Actual set-language bounded value “the relation has a value
above every ordinal in A”, not a hypothesis about old names. -/
def cofinalGraphTruth (A J G : Name B) : B :=
  allNameAll A fun a => allNameSome J fun i => allNameSome A fun b =>
    mem a b ⊓ mem (pair i b) G

/-- The totality predicate of a genuine graph-name on the given
domain, read into the given codomain. -/
def totalGraphTruth (A J G : Name B) : B :=
  allNameAll J fun i => allNameSome A fun b => mem (pair i b) G

theorem checkedCofinalGraphTruth (d a : Ordinal.{u}) (G : Name B) :
    cofinalGraphTruth (check (ordPreset a)) (check (ordPreset d)) G =
      ⨅ b : a.ToType, ⨆ i : d.ToType, ⨆ v : Ioi b, checkedGraphRead d a G i v.val := by
  classical
  unfold cofinalGraphTruth
  rw [allNameAll_checkOrdinal]
  · apply iInf_congr
    intro b
    rw [allNameSome_checkOrdinal]
    · apply iSup_congr
      intro i
      rw [allNameSome_checkOrdinal _ _ (graph_above_congr G _ _)]
      apply le_antisymm
      · apply iSup_le
        intro v
        rw [check_ordLabel_mem_exact]
        by_cases h : b < v
        · rw [ite_eq_left h,top_inf_eq]
          exact le_iSup (fun w : Ioi b => checkedGraphRead d a G i w.val) ⟨v,h⟩
        · rw [ite_eq_right h,bot_inf_eq]
          exact bot_le
      · apply iSup_le
        intro v
        apply le_iSup_of_le v.val
        rw [check_ordLabel_mem_exact,ite_eq_left (show b < v.val from v.property),top_inf_eq]
        rfl
    · exact some_of_predicate_congr _ _
        (fun i j v => (le_inf (inf_le_right.trans inf_le_left)
          ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (predicate_graph G v i j))))
  · apply some_of_predicate_congr
    intro b c i
    exact some_of_predicate_congr (check (ordPreset a))
      (fun z v => mem z v ⊓ mem (pair i v) G)
      (fun z w v => le_inf
        ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (mem_congr_item _ _ _))
        (inf_le_right.trans inf_le_right)) b c

theorem checkedTotalGraphTruth (d a : Ordinal.{u}) (G : Name B) :
    totalGraphTruth (check (ordPreset a)) (check (ordPreset d)) G =
    ⨅ i : d.ToType, ⨆ v : a.ToType, checkedGraphRead d a G i v := by
  unfold totalGraphTruth
  rw [allNameAll_checkOrdinal]
  · exact iInf_congr (fun i => allNameSome_checkOrdinal a _ (graph_second_congr G _))
  · exact some_of_predicate_congr _ _ (fun i j v => predicate_graph G v i j)

theorem checkedGraphRead_disjoint (d a : Ordinal.{u}) (G : Name B) (c : B)
    (h : c ≤ SetFormula.bankFunctionTruth (check (ordPreset a)) (check (ordPreset d)) G)
    (i : d.ToType) (v w : a.ToType) (hne : v ≠ w) :
    Disjoint (c ⊓ checkedGraphRead d a G i v) (c ⊓ checkedGraphRead d a G i w) := by
  classical
  let i₀ : Name B := check (ordLabel d i)
  let v₀ : Name B := check (ordLabel a v)
  let w₀ : Name B := check (ordLabel a w)
  have heq : beq v₀ w₀ = ⊥ := by
    unfold v₀ w₀
    rw [check_beq,ite_eq_right (fun h => hne (ordLabel_inj a v w h))]
  unfold SetFormula.bankFunctionTruth at h
  have hi := h.trans (iInf_le _ i₀)
  rw [show mem i₀ (check (ordPreset d)) = ⊤ from checkedRoster_mem_at d i,top_himp] at hi
  have hv := hi.trans (iInf_le _ v₀)
  rw [show mem v₀ (check (ordPreset a)) = ⊤ from checkedRoster_mem_at a v,top_himp] at hv
  have hw := hv.trans (iInf_le _ w₀)
  rw [show mem w₀ (check (ordPreset a)) = ⊤ from checkedRoster_mem_at a w,top_himp,heq] at hw
  apply disjoint_iff_inf_le.2
  apply le_trans _ (le_himp_iff.1 hw)
  exact le_inf (inf_le_left.trans inf_le_left)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

namespace SetFormula

def cofinalGraphAt {n : ℕ} (a j g : Fin n) : SetFormula n :=
  boundedAll a (boundedSome j.succ (boundedSome a.succ.succ
    (boolAnd (.member ((0 : Fin (n+1)).succ.succ) 0)
      (hasNamedPair ((0 : Fin (n+2)).succ) 0 g.succ.succ.succ))))

theorem cofinalGraphAt_read {n : ℕ} (a j g : Fin n) (x : Fin n → Name B) :
    eval (cofinalGraphAt a j g) x = cofinalGraphTruth (x a) (x j) (x g) := by
  simp only [cofinalGraphAt,cofinalGraphTruth,allNameAll,allNameSome,
    eval_boundedAll,eval_boundedSome,eval_boolAnd,eval,hasNamedPair_read,
    Fin.cons_zero,Fin.cons_succ]

def totalGraphAt {n : ℕ} (a j g : Fin n) : SetFormula n :=
  boundedAll j (boundedSome a.succ (hasNamedPair ((0 : Fin (n+1)).succ) 0 g.succ.succ))

theorem totalGraphAt_read {n : ℕ} (a j g : Fin n) (x : Fin n → Name B) :
    eval (totalGraphAt a j g) x = totalGraphTruth (x a) (x j) (x g) := by
  simp only [totalGraphAt,totalGraphTruth,allNameAll,allNameSome,
    eval_boundedAll,eval_boundedSome,hasNamedPair_read,Fin.cons_zero,Fin.cons_succ]

end SetFormula
end EastonBV

namespace EastonGround
open Order Set Cardinal Ordinal EastonBV EastonBV.Name

variable {P V : Type u} [Preorder P] [Preorder V]

/-- Localize an actual functional name to the Boolean event where it
is functional; totalize only outside the row support, which can add
no spurious cofinal obstruction on that event. -/
theorem Protects.partialMatrix {κ : Cardinal.{u}} (h : Protects P V κ)
    {J : Type u} (hJ : #J ≤ κ) (v₀ : V) (F : J → V → PosetRO P)
    (hD : ∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) :
    CofEvent F = ⊥ := by
  choose H hTotal hDisj hLe using fun i => totalize_partial v₀ (F i) (hD i)
  apply bot_unique
  apply le_trans _ (h J hJ H hTotal hDisj).le
  exact iInf_mono (fun _ => iSup_mono (fun i => iSup_mono (fun v => hLe i v.val)))

/-- No actual set-name can be a short cofinal graph on the checked
target. The full Boolean value of that assertion is bottom. Even
partial functional cofinal graphs are excluded. -/
theorem Protects.actualCofinalGraph {κ : Cardinal.{u}} {a d : Ordinal.{u}}
    (h : Protects P a.ToType κ) (hJ : #d.ToType ≤ κ) (v₀ : a.ToType)
    (G : Name (PosetRO P)) :
    (SetFormula.bankFunctionTruth (check (ordPreset a)) (check (ordPreset d)) G ⊓
      cofinalGraphTruth (check (ordPreset a)) (check (ordPreset d)) G) = ⊥ := by
  let c := SetFormula.bankFunctionTruth (check (ordPreset a)) (check (ordPreset d)) G
  have hRead := h.partialMatrix hJ v₀ (fun i v => c ⊓ checkedGraphRead d a G i v)
    (checkedGraphRead_disjoint d a G c le_rfl)
  apply bot_unique
  apply le_trans _ hRead.le
  rw [checkedCofinalGraphTruth]
  apply le_iInf
  intro b
  have hLe : (⨅ x : a.ToType, ⨆ i : d.ToType, ⨆ v : Ioi x, checkedGraphRead d a G i v.val) ≤
      ⨆ i : d.ToType, ⨆ v : Ioi b, checkedGraphRead d a G i v.val := iInf_le _ b
  refine (inf_le_inf_left c hLe).trans ?_
  simp only [inf_iSup_eq]
  rfl

theorem Protects.actualCofinalGraphFormula {κ : Cardinal.{u}} {a d : Ordinal.{u}}
    (h : Protects P a.ToType κ) (hJ : #d.ToType ≤ κ) (v₀ : a.ToType)
    {n : ℕ} (A J G : Fin n) (x : Fin n → Name (PosetRO P))
    (hA : x A = check (ordPreset a)) (hD : x J = check (ordPreset d)) :
    SetFormula.eval (SetFormula.boolAnd (SetFormula.bankFunctionAt A J G)
      (SetFormula.cofinalGraphAt A J G)) x = ⊥ := by
  rw [SetFormula.eval_boolAnd,SetFormula.bankFunctionAt_read,
    SetFormula.cofinalGraphAt_read,hA,hD]
  exact h.actualCofinalGraph hJ v₀ (x G)

end EastonGround

#print axioms EastonGround.Protects.actualCofinalGraphFormula
#print axioms EastonBV.checkedCofinalGraphTruth
#print axioms EastonBV.checkedTotalGraphTruth
#print axioms EastonGround.Protects.actualCofinalGraph

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace EastonGround
open Set Order Cardinal Ordinal
variable {P Q V : Type u} [Preorder P] [Preorder Q] [Preorder V]

theorem Protects.ofROIso {κ : Cardinal.{u}} (h : Protects Q V κ)
    (T : PosetRO P ≃o PosetRO Q) : Protects P V κ := by
  intro J hJ F ht hu
  let G (i : J) (v : V) := T (F i v)
  have hG (i : J) : (⨆ v, G i v) = ⊤ := by
    change (⨆ v, T (F i v)) = ⊤
    rw [← T.map_iSup,ht,T.map_top]
  have hD (i : J) (x y : V) (hxy : x ≠ y) : Disjoint (G i x) (G i y) := by
    rw [disjoint_iff]
    change T (F i x) ⊓ T (F i y) = ⊥
    rw [← T.map_inf,disjoint_iff.1 (hu i x y hxy),T.map_bot]
  have hm : T (CofEvent F) = CofEvent G := by
    simp only [CofEvent,T.map_iInf,T.map_iSup,G]
  exact T.injective (hm.trans ((h J hJ G hG hD).trans T.map_bot.symm))

theorem Protects.orderIso {κ : Cardinal.{u}} (h : Protects Q V κ) (e : P ≃o Q) :
    Protects P V κ :=
  h.ofROIso (denseROIso e (fun _ _ => e.le_iff_le) (fun q => ⟨e.symm q,by simp⟩)).symm

theorem Protects.ofDenseEmbedding {κ : Cardinal.{u}} (h : Protects P V κ)
    (e : P → Q) (he : ∀ p p', e p ≤ e p' ↔ p ≤ p') (hD : ∀ q, ∃ p, e p ≤ q) :
    Protects Q V κ := h.ofROIso (denseROIso e he hD)

/-- Only a change from the complement of the strict initial
interval to the inclusive tail; reuse the existing full split. -/
def splitAt {I : Type u} [LinearOrder I] (A : I → Type u) [∀ i, Preorder (A i)]
    (i : I) :
    ((j : I) → A j) ≃o (((j : Iio i) → A j) × ((j : Ici i) → A j)) := by
  classical
  let e : ((j : {j // ¬ j < i}) → A j) ≃o ((j : Ici i) → A j) :=
    { toFun := fun f j => f ⟨j,j.property.not_gt⟩
      invFun := fun f j => f ⟨j,le_of_not_gt j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => ⟨fun h j => h ⟨j,le_of_not_gt j.property⟩,
        fun h j => h ⟨j,j.property.not_gt⟩⟩ }
  let e' : (((j : Iio i) → A j) × ((j : {j // ¬ j < i}) → A j)) ≃o
      (((j : Iio i) → A j) × ((j : Ici i) → A j)) :=
    { toFun := fun p => (p.1,e p.2)
      invFun := fun p => (p.1,e.symm p.2)
      left_inv := fun p => Prod.ext rfl (e.symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl (e.apply_symm_apply p.2)
      map_rel_iff' := fun {_ _} => and_congr_right (fun _ => e.le_iff_le) }
  exact (SparseSpectrum.splitFullProduct (Q := A) (· < i)).trans e'

/-- Exact predecessor split of an inclusive initial interval,
retaining the actual maximal coordinate, not a substitute forcing. -/
def splitHeadAtMax {I : Type u} [LinearOrder I] (A : I → Type u)
    [∀ i, Preorder (A i)] (i : I) (j : Iio i) (hMax : ∀ k : Iio i, k ≤ j) :
    ((k : Iio i) → A k) ≃o (((k : Iio j.val) → A k) × A j) := by
  classical
  let back (g : ((k : Iio j.val) → A k) × A j) (k : Iio i) : A k :=
    if h : k.val < j.val then g.1 ⟨k,h⟩
    else cast (congrArg A (le_antisymm (show k.val ≤ j.val from hMax k) (le_of_not_gt h)).symm) g.2
  refine
    { toFun := fun f => (fun k => f ⟨k,k.property.trans j.property⟩,f j)
      invFun := back
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · intro f
    funext k
    unfold back
    split
    · rfl
    · rename_i h
      have he : k = j := Subtype.ext (le_antisymm (hMax k) (le_of_not_gt h))
      subst k
      rfl
  · intro g
    apply Prod.ext
    · funext k
      exact dite_eq_left k.property
    · exact dite_eq_right (lt_irrefl _)
  · intro f g
    constructor
    · intro h k
      rcases lt_or_eq_of_le (hMax k) with hlt | rfl
      · exact h.1 ⟨k,hlt⟩
      · exact h.2
    · intro h
      exact ⟨fun k => h ⟨k,k.property.trans j.property⟩,h j⟩

theorem stage_nonempty_of_regular {ψ : Cardinal.{u}} (hψ : ψ.IsRegular) :
    Nonempty (DeltaCount.Stage ψ) := by
  rw [← Cardinal.mk_ne_zero_iff,DeltaCount.Stage,mk_ord_toType]
  exact (aleph0_pos.trans_le hψ.aleph0_le).ne'

/-- All regular-length downward cofinality tests are ruled out in
the actual full ground product. The block assumption is ONLY the
still separately required preservation by each actual block. -/
theorem groundScale_regularSource_protects {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, SparseSpectrum.ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (hBlock : ∀ i (ρ ψ : Cardinal.{u}), ρ.IsRegular → ψ.IsRegular → ρ < ψ →
      Protects (Q i) (DeltaCount.Stage ψ) ρ)
    {ρ ψ : Cardinal.{u}} (hρ : ρ.IsRegular) (hψ : ψ.IsRegular) (hρψ : ρ < ψ) :
    Protects ((i : SparseSpectrum.Index κ) → Q i) (DeltaCount.Stage ψ) ρ := by
  classical
  let I := SparseSpectrum.Index κ
  by_cases htop : succ κ < ψ
  · exact Protects.of_cc hψ hρψ (SparseNames.cc_of_card_lt
      ((A.product_bounds hκ Q hsize gch).2.2.trans_lt htop))
  have hρκ : ρ < κ := by
    apply lt_of_le_of_ne (lt_succ_iff.1 (hρψ.trans_le (le_of_not_gt htop)))
    exact fun he => hκ.not_isRegular (he ▸ hρ)
  have hExists := A.cofinal ρ hρκ
  let i := wellFounded_lt.min (fun j : I => ρ < A.ν j) hExists
  have hSmall : ρ < A.ν i := wellFounded_lt.prop_min hExists
  have hBefore (j : Iio i) : A.ν j ≤ ρ := by
    apply le_of_not_gt
    intro h
    have hh : j.val ∈ {t : I | ρ < A.ν t} := h
    exact (wellFounded_lt.not_lt_min {t : I | ρ < A.ν t} hh) (show j.val < i from j.property)
  have hHead : Protects ((j : Iio i) → Q j) (DeltaCount.Stage ψ) ρ := by
    by_cases hNE : Nonempty (Iio i)
    · by_cases hMax : ∃ j : Iio i, ∀ k : Iio i, k ≤ j
      · obtain ⟨j,hMax⟩ := hMax
        let _ : Nonempty (DeltaCount.Stage ψ) := stage_nonempty_of_regular hψ
        have hEarlier : #((k : Iio j.val) → Q k) ≤ ρ :=
          ((A.product_bounds hκ Q hsize gch).1 j).le.trans (hBefore j)
        exact (Protects.small_left hρ.aleph0_le hEarlier
          (hBlock j ρ ψ hρ hψ hρψ)).orderIso (splitHeadAtMax Q i j hMax)
      · apply Protects.of_cc hψ hρψ
        exact SparseNames.limit_cut_head_cc A Q hsize gch i hNE (fun j => by
          by_contra! h
          exact hMax ⟨j,h⟩) hρ hρψ hBefore
    · have _ : IsEmpty (Iio i) := not_nonempty_iff.mp hNE
      apply Protects.of_cc hψ hρψ
      apply SparseNames.cc_of_card_lt
      exact (le_of_eq (Cardinal.mk_eq_one _)).trans_lt (Cardinal.one_lt_aleph0.trans_le hψ.aleph0_le)
  apply Protects.orderIso _ (splitAt Q i)
  apply Protects.of_head_capture hHead
  intro J hJ
  exact ro_short_at_actual_cut hκ A Q D hdense hclosed hsize gch i (hJ.trans_lt hSmall)

end EastonGround

namespace EastonGround
open Set Order Cardinal Ordinal

variable {P : Type u} [Preorder P]

theorem Protects.of_closedBelow {ν ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρψ : ρ < ψ)
    (hρν : ρ < ν) (hP : SparseSpectrum.ClosedBelow ν P) :
    Protects P (DeltaCount.Stage ψ) ρ := by
  intro J hJ F ht hu
  apply bot_unique
  intro p hp
  have hTot (i : J) : condition p ≤ ⨆ v, F i v := by rw [ht]; exact le_top
  obtain ⟨q,hqp,f,hf⟩ := ro_decide_short ν hP (hJ.trans_lt hρν) F p hTot
  have hEq : cof (DeltaCount.Stage ψ) = ψ := DeltaCount.stage_cof hψ
  have hlt : #(range f) < cof (DeltaCount.Stage ψ) :=
    (mk_range_le.trans hJ).trans_lt (hEq.symm ▸ hρψ)
  obtain ⟨b,hb⟩ : BddAbove (range f) :=
    BddAbove.of_not_isCofinal (fun h => hlt.not_ge (cof_le h))
  have hq := (CofEvent F : LowerSet P).lower hqp hp
  have hRead : condition q ≤ ⨆ i : J, ⨆ v : Ioi b, F i v.val :=
    (condition_le_iff _ _).2 ((roSet_iInf _ _).1 hq b)
  obtain ⟨r,hr,j,hj⟩ := condition_choose hRead
  obtain ⟨w,hw,v,hv⟩ := condition_choose hj
  have hv' : v.val ≠ f j := fun e => v.property.not_ge (e.symm ▸ hb (mem_range_self j))
  have hf' := (condition_mono (hw.trans hr)).trans (hf j)
  have hb' := (le_inf hv hf').trans (disjoint_iff.1 (hu j v.val (f j) hv')).le
  exact roSet_bot w ((condition_le_iff _ _).1 hb')

theorem Protects.of_dense_closedBelow {ν ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular)
    (hρψ : ρ < ψ) (hρν : ρ < ν)
    (D : P → Prop) (hD : ∀ p, ∃ q : Subtype D, q.val ≤ p)
    (hP : SparseSpectrum.ClosedBelow ν (Subtype D)) :
    Protects P (DeltaCount.Stage ψ) ρ :=
  (Protects.of_closedBelow hψ hρψ hρν hP).ofDenseEmbedding Subtype.val (fun _ _ => Iff.rfl) hD

/-- The only local protection that is not a direct consequence of
the literal dense closure and η-cc is the ν→ν⁺ test. -/
theorem lockedBlock_protects_of_middle {ν : Cardinal.{u}}
    (D : P → Prop) (hD : ∀ p, ∃ q : Subtype D, q.val ≤ p)
    (hClosed : SparseSpectrum.ClosedBelow ν (Subtype D))
    (hCC : DeltaCount.ChainCondition (succ (succ ν)) (@SparseNames.Compatible P _))
    (hMiddle : Protects P (DeltaCount.Stage (succ ν)) ν)
    {ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρψ : ρ < ψ) :
    Protects P (DeltaCount.Stage ψ) ρ := by
  by_cases hCut : ρ < ν
  · exact Protects.of_dense_closedBelow hψ hρψ hCut D hD hClosed
  · by_cases hLarge : succ (succ ν) ≤ ψ
    · exact Protects.of_cc hψ hρψ (SparseNames.cc_mono hCC hLarge)
    · have hψ' : ψ ≤ succ ν := lt_succ_iff.1 (lt_of_not_ge hLarge)
      have hνρ : ν ≤ ρ := le_of_not_gt hCut
      have hρ' : ρ ≤ ν := lt_succ_iff.1 (hρψ.trans_le hψ')
      have he : ρ = ν := hρ'.antisymm hνρ
      have he' : ψ = succ ν := hψ'.antisymm (succ_le_of_lt (he ▸ hρψ))
      subst ρ
      subst ψ
      exact hMiddle

end EastonGround
namespace EastonGround
open Set Order Cardinal Ordinal

variable {P V : Type u} [Preorder P] [LinearOrder V] [WellFoundedLT V]

/-- Bounded-cover promotion: if each subbank is already known to
have bounded range, a short bank of bounds bounds their exact union.
The bound is decided below a refinement, and is not assumed ground-
constant at all conditions. -/
theorem noCofEvent_of_bounded_cover {ρ : Cardinal.{u}} {J K : Type u}
    (h : Protects P V ρ) (hK : #K ≤ ρ) (S : K → Set J)
    (hCover : ∀ j : J, ∃ k : K, j ∈ S k)
    (F : J → V → PosetRO P) (hSmall : ∀ k, CofEvent (fun (j : S k) => F j.val) = ⊥) :
    CofEvent F = ⊥ := by
  let E (k : K) (b : V) : PosetRO P := (⨆ j : S k, ⨆ v : Ioi b, F j.val v.val)ᶜ
  have hTotal (k : K) : (⨆ b, E k b) = ⊤ := by
    have he := congrArg (fun z : PosetRO P => zᶜ) (hSmall k)
    simpa only [CofEvent,compl_iInf,compl_bot,E] using he
  have hMono (k : K) : Monotone (E k) := by
    intro a b hab
    apply compl_le_compl
    apply iSup_mono
    intro j
    exact iSup_le (fun v => le_iSup (fun w : Ioi a => F j.val w.val)
      ⟨v.val,hab.trans_lt v.property⟩)
  apply bot_unique
  intro p hp
  obtain ⟨q,hqp,b,hRead⟩ := joint_witness_bound h hK E p hTotal
  have hBound (k : K) : condition q ≤ E k b :=
    (hRead k).trans (iSup_le (fun v => hMono k v.property))
  have hAll : condition q ≤ ⨆ j : J, ⨆ v : Ioi b, F j v.val :=
    (condition_le_iff _ _).2 ((roSet_iInf _ _).1 ((CofEvent F : LowerSet P).lower hqp hp) b)
  obtain ⟨r,hr,j,hj⟩ := condition_choose hAll
  obtain ⟨w,hw,v,hv⟩ := condition_choose hj
  obtain ⟨k,hk⟩ := hCover j
  have hSlot : F j v.val ≤ ⨆ j : S k, ⨆ v : Ioi b, F j.val v.val :=
    le_iSup_of_le ⟨j,hk⟩ (le_iSup (fun x : Ioi b => F j x.val) v)
  exact roSet_bot w ((condition_le_iff _ _).1
    ((le_inf (hv.trans hSlot) ((condition_mono (hw.trans hr)).trans (hBound k))).trans
      inf_compl_eq_bot.le))

theorem Protects.singularDomain {ρ : Cardinal.{u}} (hρ : ρ.IsSingular)
    (hprev : ∀ τ < ρ, Protects P V τ) :
    Protects P V ρ := by
  classical
  intro J hJ F ht hd
  let K := ρ.ord.cof.ord.ToType
  have hCardK : #K = ρ.ord.cof := mk_ord_toType _
  obtain ⟨e⟩ := (Cardinal.le_def J ρ.ord.ToType).1 (hJ.trans_eq (mk_ord_toType _).symm)
  obtain ⟨f,hf⟩ := Ordinal.exists_isFundamentalSeq (o := ρ.ord) rfl
  let cut (t : K) : ρ.ord.ToType := Ordinal.ToType.mk (f t.toOrd)
  let S (t : K) : Set J := {j | e j ≤ cut t}
  have hS : ∀ j, ∃ t, j ∈ S t := by
    intro j
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := hf.isCofinal_range (e j).toOrd
    refine ⟨Ordinal.ToType.mk z,?_⟩
    change e j ≤ Ordinal.ToType.mk (f (Ordinal.ToType.mk z).toOrd)
    simp only [Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]
    exact (Ordinal.ToType.mk.symm.le_iff_le).1 (by simpa only [OrderIso.symm_apply_apply] using hz)
  have hSmall (t : K) : #(S t) < ρ := by
    let _ : NoMaxOrder ρ.ord.ToType := Cardinal.noMaxOrder hρ.aleph0_le
    obtain ⟨w,hw⟩ := exists_gt (cut t)
    let E (j : S t) : Iio w :=
      ⟨e j.val,(show e j.val ≤ cut t from j.property).trans_lt hw⟩
    have he : Function.Injective E :=
      fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
    have hOrd : Cardinal.ord #(ρ.ord.ToType) = typeLT ρ.ord.ToType := by
      rw [mk_ord_toType]
      exact (type_toType _).symm
    exact (Cardinal.mk_le_of_injective he).trans_lt
      ((Cardinal.mk_Iio_lt w hOrd).trans_eq (mk_ord_toType _))
  apply noCofEvent_of_bounded_cover (hprev ρ.ord.cof hρ.cof_ord_lt) hCardK.le S hS F
  intro t
  exact hprev #(S t) (hSmall t) (S t) le_rfl (fun j => F j.val)
    (fun j => ht j.val) (fun j => hd j.val)

end EastonGround
namespace EastonGround
open Set Order Cardinal Ordinal

/-- Conditional product-preservation spine. No source size below the
ground regular target is omitted, including finite and singular
lengths. The one input still required for the printed construction
is the actual middle preservation of each concrete block. -/
theorem groundScale_allSource_protects_of_middle {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, SparseSpectrum.ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (hcc : ∀ i, DeltaCount.ChainCondition (succ (succ (A.ν i))) (@SparseNames.Compatible (Q i) _))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (hMiddle : ∀ i, Protects (Q i) (DeltaCount.Stage (succ (A.ν i))) (A.ν i))
    {ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρψ : ρ < ψ) :
    Protects ((i : SparseSpectrum.Index κ) → Q i) (DeltaCount.Stage ψ) ρ := by
  classical
  let P₀ := (i : SparseSpectrum.Index κ) → Subtype (D i)
  let P₁ := (i : SparseSpectrum.Index κ) → Q i
  let e (p : P₀) : P₁ := fun i => (p i).val
  have hDense (p : P₁) : ∃ q : P₀, e q ≤ p := by
    choose q hq using fun i => hdense i (p i)
    exact ⟨q,hq⟩
  have hClosed : SparseSpectrum.ClosedBelow ℵ₀ P₀ :=
    SparseSpectrum.closedBelow_fullPi (fun i => (hclosed i).mono (A.regular i).aleph0_le)
  revert hρψ
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    intro hρψ
    rcases lt_aleph0_or_isRegular_or_isSingular (c := ρ) with hfin | hreg | hsing
    · exact (Protects.of_closedBelow hψ hρψ hfin hClosed).ofDenseEmbedding e
        (fun _ _ => Iff.rfl) hDense
    · exact groundScale_regularSource_protects hκ A Q D hdense hclosed hsize gch
        (fun i _ _ _ hψ' hρψ' => lockedBlock_protects_of_middle (D i) (hdense i)
          (hclosed i) (hcc i) (hMiddle i) hψ' hρψ') hreg hψ hρψ
    · exact Protects.singularDomain hsing (fun τ ht => ih τ ht (ht.trans hρψ))

/-- Actual first-order set-language truth in the regular-open
completion of the original full product, at every old regular
target and every old smaller domain ordinal. -/
theorem groundScale_noActualCofinalGraph_of_middle {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : SparseSpectrum.GroundScale κ θ) (Q : SparseSpectrum.Index κ → Type u)
    [∀ i, Preorder (Q i)] (D : ∀ i, Q i → Prop)
    (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
    (hclosed : ∀ i, SparseSpectrum.ClosedBelow (A.ν i) (Subtype (D i)))
    (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
    (hcc : ∀ i, DeltaCount.ChainCondition (succ (succ (A.ν i))) (@SparseNames.Compatible (Q i) _))
    (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
    (hMiddle : ∀ i, Protects (Q i) (DeltaCount.Stage (succ (A.ν i))) (A.ν i))
    {d : Ordinal.{u}} {ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hD : d < ψ.ord)
    (G : EastonBV.Name (PosetRO ((i : SparseSpectrum.Index κ) → Q i))) :
    (EastonBV.SetFormula.bankFunctionTruth (EastonBV.Name.check (EastonBV.ordPreset ψ.ord))
        (EastonBV.Name.check (EastonBV.ordPreset d)) G ⊓
      EastonBV.cofinalGraphTruth (EastonBV.Name.check (EastonBV.ordPreset ψ.ord))
        (EastonBV.Name.check (EastonBV.ordPreset d)) G) = ⊥ := by
  have hρψ : #d.ToType < ψ := by simpa only [mk_toType,lt_ord] using hD
  have hp := groundScale_allSource_protects_of_middle hκ A Q D hdense hclosed hsize
    hcc gch hMiddle hψ hρψ
  exact hp.actualCofinalGraph le_rfl (Classical.choice (stage_nonempty_of_regular hψ)) G

end EastonGround
namespace EastonBV.Name
open Set Order
variable {B C : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]

/-- The ground shape of a W-name is unchanged by passage to the
literal regular-open order isomorphism (for example a product cut).
Only its existing Boolean weights move. -/
def mapWeights (e : B ≃o C) : Name B → Name C
  | .sup I x w => .sup I (fun i => mapWeights e (x i)) (fun i => e (w i))

private theorem mapWeights_himp (e : B ≃o C) (a b : B) :
    e (a ⇨ b) = e a ⇨ e b := by
  rw [himp_eq,himp_eq,e.map_sup,map_compl']

theorem mapWeights_beq (e : B ≃o C) (x y : Name B) :
    beq (mapWeights e x) (mapWeights e y) = e (beq x y) := by
  induction x generalizing y with
  | sup I f a ih =>
    cases y with
    | sup J g b =>
      simp only [mapWeights,beq,ih,e.map_inf,e.map_iInf,e.map_iSup,mapWeights_himp]

theorem mapWeights_mem (e : B ≃o C) (x y : Name B) :
    mem (mapWeights e x) (mapWeights e y) = e (mem x y) := by
  cases y with
  | sup J g b =>
    simp only [mapWeights,mem,idx,item,weight,mapWeights_beq,e.map_iSup,e.map_inf]

theorem mapWeights_check (e : B ≃o C) (x : PSet.{u}) :
    mapWeights e (check x) = check x := by
  induction x with
  | mk I f ih =>
    simp only [check,mapWeights,ih,e.map_top]

theorem mapWeights_symm (e : B ≃o C) (x : Name B) :
    mapWeights e.symm (mapWeights e x) = x := by
  induction x with
  | sup I f a ih =>
    simp only [mapWeights,ih,e.symm_apply_apply]

theorem mapWeights_surjective (e : B ≃o C) : Function.Surjective (mapWeights e) :=
  fun x => ⟨mapWeights e.symm x,by simpa only [OrderIso.symm_symm] using mapWeights_symm e.symm x⟩

end EastonBV.Name

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name

variable {P I J : Type u} [Preorder P]

/-- Dependent lookup table version of the original short-name
decision lemma. No common size bound is imposed on the individual
banks of possible names. -/
theorem decide_dependent_short {c : Cardinal.{u}} (hP : SparseSpectrum.ClosedBelow c P)
    (hI : #I < c) (K : I → Type u) (F : (i : I) → K i → PosetRO P) (p : P)
    (hTot : ∀ i, condition p ≤ ⨆ x, F i x) :
    ∃ q ≤ p, ∃ a : (i : I) → K i, ∀ i, condition q ≤ F i (a i) := by
  let D (i : I) (q : Iic p) := ∃ x, condition q.val ≤ F i x
  have hD i (q : Iic p) : ∃ r ≤ q, D i r := by
    obtain ⟨r,hr,x,hx⟩ := condition_choose ((condition_mono q.property).trans (hTot i))
    exact ⟨⟨r,hr.trans q.property⟩,hr,x,hx⟩
  have hd i {r q : Iic p} (h : r ≤ q) : D i q → D i r := by
    rintro ⟨x,hx⟩
    exact ⟨x,(condition_mono (show r.val ≤ q.val from h)).trans hx⟩
  obtain ⟨q,_,h⟩ := meet_small_dense (ShelahDensity.below_closed hP p) hI D hD
    (fun i _ _ h => hd i h) ⟨p,le_rfl⟩
  choose a ha using h
  exact ⟨q.val,q.property,a,ha⟩

/-- A single old tuple of code indices captures every trace piece
below one stronger condition. The symbols may denote different
actual head names at different cuts; no precomputed selector is
given. -/
theorem capture_all_named_traces_short {c : Cardinal.{u}}
    (hP : SparseSpectrum.ClosedBelow c P) (hI : #I < c)
    (K : I → Type u) (L : J → PSet.{u}) (S : I → Set J)
    (render : (i : I) → K i → J → PosetRO P)
    (X : Name (PosetRO P)) (p : P)
    (hCoverage : ∀ i, ∀ q ≤ p, ∃ r ≤ q, ∃ a : K i, ∀ j ∈ S i,
      condition r ⊓ mem (check (L j)) X = condition r ⊓ render i a j) :
    ∃ q ≤ p, ∃ a : (i : I) → K i, ∀ i j, j ∈ S i →
      condition q ⊓ mem (check (L j)) X = condition q ⊓ render i (a i) j := by
  let read (i : I) (a : K i) : PosetRO P :=
    ⨅ j : S i, ((mem (check (L j.val)) X ⇨ render i a j.val) ⊓
      (render i a j.val ⇨ mem (check (L j.val)) X))
  have hTot (i : I) : condition p ≤ ⨆ a, read i a := by
    rw [condition_le_iff]
    apply (roSet_iSup _ _).2
    intro q hq
    obtain ⟨r,hr,a,hrA⟩ := hCoverage i q hq
    refine ⟨r,hr,a,(condition_le_iff _ _).1 ?_⟩
    apply le_iInf
    intro j
    apply le_inf <;> rw [le_himp_iff]
    · rw [hrA j.val j.property]
      exact inf_le_right
    · rw [← hrA j.val j.property]
      exact inf_le_right
  obtain ⟨q,hq,a,hA⟩ := decide_dependent_short hP hI K read p hTot
  refine ⟨q,hq,a,?_⟩
  intro i j hj
  have h := (hA i).trans (iInf_le (fun t : S i =>
    ((mem (check (L t.val)) X ⇨ render i (a i) t.val) ⊓
      (render i (a i) t.val ⇨ mem (check (L t.val)) X))) ⟨j,hj⟩)
  exact le_antisymm
    (le_inf inf_le_left (le_himp_iff.1 (h.trans inf_le_left)))
    (le_inf inf_le_left (le_himp_iff.1 (h.trans inf_le_right)))

end EastonGround

namespace EastonGround
open Set Order Cardinal EastonBV EastonBV.Name
variable {P X U : Type u} [Preorder P]

/-- The condition basis of every original regular-open event. -/
theorem event_eq_iSup_actual_conditions (D : PosetRO P) :
    D = ⨆ p : {p // condition p ≤ D}, condition p.val := by
  apply le_antisymm
  · intro p hp
    exact (condition_le_iff _ _).1 (le_iSup_of_le
      (⟨p,(condition_le_iff _ _).2 hp⟩ : {p // condition p ≤ D}) le_rfl)
  · exact iSup_le (fun p => p.property)

/-- Ground graph used at one fixed condition, before any external
generic filter. Applied to conditions with identical first coordinate
this records precisely which adjacency bits are forced there. -/
def originalConditionGuest (D : X → X → PosetRO P) (s t : P × X) : Prop :=
  s.1 = t.1 ∧ condition s.1 ≤ D s.2 t.2

def universalTupleTruth (H : U → U → Prop) (a b : P → U) : PosetRO P :=
  ⨆ p : {p // H (a p) (b p)}, condition p.val

def conditionTuple (e : P × X ↪ U) (x : X) (p : P) : U := e (p,x)

omit [Preorder P] in
theorem conditionTuple_inj [Nonempty P] (e : P × X ↪ U) :
    Function.Injective (conditionTuple e) := by
  intro x y he
  let p : P := Classical.choice inferInstance
  exact congrArg Prod.snd (e.injective (congrFun he p))

/-- The tuple graph in the printed small-forcing upper proof has
the exact named guest truth at both edges and nonedges, not just
the existential direction on edges. -/
theorem smallForcing_actualTupleRead (D : X → X → PosetRO P)
    (H : U → U → Prop) (e : P × X ↪ U)
    (hE : ∀ s t, H (e s) (e t) ↔ originalConditionGuest D s t)
    (x y : X) :
    universalTupleTruth H (conditionTuple e x) (conditionTuple e y) = D x y := by
  unfold universalTupleTruth
  have he : {p | H (conditionTuple e x p) (conditionTuple e y p)} =
      {p | condition p ≤ D x y} := by
    ext p
    exact (hE (p,x) (p,y)).trans (and_iff_right rfl)
  have ht : (⨆ p : {p | H (conditionTuple e x p) (conditionTuple e y p)}, condition p.val) =
      ⨆ p : {p | condition p ≤ D x y}, condition p.val := by rw [he]
  exact ht.trans (event_eq_iSup_actual_conditions (D x y)).symm

omit [Preorder P] in
theorem groundTupleCount_eq {t ε : Cardinal.{u}} (hU : #U = t) (hP : #P = ε)
    (hPow : t ^ ε = t) : #(P → U) = t := by
  simp only [mk_arrow,lift_id,hU,hP,hPow]

end EastonGround

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name
variable {P I : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

structure OrdinalDecision (D : Type u) [CompleteBooleanAlgebra D] (d : Ordinal.{u}) where
  cell : d.ToType → D
  total : (⨆ x, cell x) = ⊤
  disjoint : ∀ x y, x ≠ y → Disjoint (cell x) (cell y)

noncomputable def OrdinalDecision.decode {d : Ordinal.{u}} (S : OrdinalDecision B d) : N :=
  mix S.cell (fun x => check (ordLabel d x))

/-- Normalize a genuinely named ordinal locally, without requiring a
condition to decide it. The original name is preserved on the whole
local context, and may take many values there. -/
theorem namedOrdinal_localPartition {d : Ordinal.{u}} (d₀ : d.ToType)
    (Z : N) (c : B) (hZ : c ≤ mem Z (check (ordPreset d))) :
    ∃ S : OrdinalDecision B d, c ≤ beq Z S.decode := by
  classical
  let R (x : d.ToType) := c ⊓ beq Z (check (ordLabel d x))
  have hDisj (x y : d.ToType) (hne : x ≠ y) : Disjoint (R x) (R y) := by
    apply disjoint_iff_inf_le.2
    have H : R x ⊓ R y ≤ beq (check (ordLabel d x)) (check (ordLabel d y)) := by
      have hx : R x ⊓ R y ≤ beq Z (check (ordLabel d x)) :=
        inf_le_left.trans (inf_le_right : R x ≤ beq Z (check (ordLabel d x)))
      have hy : R x ⊓ R y ≤ beq Z (check (ordLabel d y)) :=
        inf_le_right.trans (inf_le_right : R y ≤ beq Z (check (ordLabel d y)))
      exact (le_inf (hx.trans (beq_symm _ _).le) hy).trans (beq_trans _ _ _)
    exact H.trans_eq (by rw [check_beq,ite_eq_right (fun h => hne (ordLabel_inj d x y h))])
  obtain ⟨S,hTot,hD,hR⟩ := totalize_partial d₀ R hDisj
  let T : OrdinalDecision B d := ⟨S,hTot,hD⟩
  refine ⟨T,?_⟩
  rw [checkedRoster_mem] at hZ
  have hOld : c ≤ ⨆ x, R x := by rw [← inf_iSup_eq]; exact le_inf le_rfl hZ
  apply hOld.trans
  apply iSup_le
  intro x
  have hm : S x ≤ beq T.decode (check (ordLabel d x)) :=
    mix_at S (fun i => check (ordLabel d i)) hD x
  exact (le_inf inf_le_right ((hR x).trans (hm.trans (beq_symm _ _).le))).trans
    (beq_trans _ _ _)

def conditionPartitionGraph {d : Ordinal.{u}} (H : N)
    (x y : P × OrdinalDecision B d) : Prop :=
  x ≠ y ∧ x.1 = y.1 ∧
    condition x.1 ≤ mem (pair x.2.decode y.2.decode) H ∧
    condition x.1 ≤ mem (pair y.2.decode x.2.decode) H

/-- One named host reflects all literal ground adjacency signs that
are realized under one condition. The named vertex labels are not
required to be decided, only the bits on the supplied ground guest. -/
theorem smallForcing_commonCondition_descent {d : Ordinal.{u}} (d₀ : d.ToType)
    (G : I → I → Prop) (hSym : ∀ x y, G x y → G y x) (hIr : ∀ x, ¬ G x x)
    (H : N) (q : P) (Z : I → N)
    (hZ : ∀ x, condition q ≤ mem (Z x) (check (ordPreset d)))
    (hInj : ∀ x y, x ≠ y → condition q ≤ (beq (Z x) (Z y))ᶜ)
    (hPos : ∀ x y, G x y → condition q ≤ mem (pair (Z x) (Z y)) H)
    (hNeg : ∀ x y, ¬ G x y → condition q ≤ (mem (pair (Z x) (Z y)) H)ᶜ) :
    ∃ e : I ↪ P × OrdinalDecision B d, ∀ x y, conditionPartitionGraph H (e x) (e y) ↔ G x y := by
  choose C hC using fun x => namedOrdinal_localPartition d₀ (Z x) (condition q) (hZ x)
  let e (x : I) := (q,C x)
  have hDiff (x y : I) (hne : x ≠ y) : e x ≠ e y := by
    intro he
    have he' : C x = C y := congrArg Prod.snd he
    have hEq : condition q ≤ beq (Z x) (Z y) := by
      refine (le_inf (hC x) ?_).trans (beq_trans _ _ _)
      simpa only [he',beq_symm ((C y).decode) (Z y)] using hC y
    exact roSet_bot q ((condition_le_iff _ _).1
      ((le_inf hEq (hInj x y hne)).trans inf_compl_eq_bot.le))
  have hCongr (x y : I) :
      condition q ⊓ mem (pair ((C x).decode) ((C y).decode)) H =
      condition q ⊓ mem (pair (Z x) (Z y)) H := by
    have h := pair_congr (hC x) (hC y)
    apply le_antisymm
    · rw [beq_symm] at h
      exact le_inf inf_le_left ((le_inf (inf_le_left.trans h) inf_le_right).trans (mem_congr_item _ _ _))
    · exact le_inf inf_le_left ((le_inf (inf_le_left.trans h) inf_le_right).trans (mem_congr_item _ _ _))
  refine ⟨⟨e,fun x y h => by by_contra! hn; exact hDiff x y hn h⟩,?_⟩
  intro x y
  constructor
  · intro h
    by_contra hn
    have hp : condition q ≤ mem (pair (Z x) (Z y)) H := by
      have hp' : condition q ≤ mem (pair ((C x).decode) ((C y).decode)) H := h.2.2.1
      exact ((inf_eq_left.2 hp').symm.trans (hCongr x y)).trans_le inf_le_right
    exact roSet_bot q ((condition_le_iff _ _).1 ((le_inf hp (hNeg x y hn)).trans inf_compl_eq_bot.le))
  · intro h
    have pos (x y : I) (h : G x y) :
        condition q ≤ mem (pair ((C x).decode) ((C y).decode)) H :=
      ((inf_eq_left.2 (hPos x y h)).symm.trans (hCongr x y).symm).trans_le inf_le_right
    have hne : x ≠ y := by
      intro e
      subst y
      exact hIr x h
    exact ⟨hDiff _ _ hne,rfl,pos _ _ h,pos _ _ (hSym _ _ h)⟩

end EastonGround

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- An actual ordinal partition has a single deciding antichain
labelled by the chosen value at each retained condition. -/
theorem ordinalDecision_conditionCode {d : Ordinal.{u}} (R : OrdinalDecision B d) :
    ∃ f : P → Option d.ToType,
      ∀ v, R.cell v = ⨆ q : {q : P // f q = some v}, condition q.val := by
  classical
  let D (p : P) := ∃ v, condition p ≤ R.cell v
  have hD : SparseNames.DenseBelow D := by
    intro p
    have h : condition p ≤ ⨆ v : d.ToType, R.cell v := by rw [R.total]; exact le_top
    obtain ⟨q,hq,v,hv⟩ := condition_choose h
    exact ⟨q,hq,v,hv⟩
  obtain ⟨S,hS,_,hMeet⟩ := SparseNames.exists_deciding_antichain D hD
  let f (p : P) := if hp : p ∈ S then some (Classical.choose (hS p hp)) else none
  have hRead (p : P) (hp : p ∈ S) :
      condition p ≤ R.cell (Classical.choose (hS p hp)) := Classical.choose_spec (hS p hp)
  have hSome {p : P} {v : d.ToType} (hp : f p = some v) : condition p ≤ R.cell v := by
    unfold f at hp
    split at hp
    · rename_i hs
      exact (Option.some.inj hp) ▸ hRead p hs
    · cases hp
  refine ⟨f,fun v => le_antisymm ?_ (iSup_le (fun q => hSome q.property))⟩
  intro p hp
  apply (roSet_iSup _ _).2
  intro q hqp
  have hq := (R.cell v : LowerSet P).lower hqp hp
  obtain ⟨s,hs,r,hrq,hrs⟩ := hMeet q
  let w := Classical.choose (hS s hs)
  have hRv : condition r ≤ R.cell v :=
    (condition_le_iff _ _).2 ((R.cell v : LowerSet P).lower hrq hq)
  have hRw : condition r ≤ R.cell w := (condition_mono hrs).trans (hRead s hs)
  have he : w = v := by
    by_contra! hn
    exact roSet_bot r ((condition_le_iff _ _).1
      ((le_inf hRw hRv).trans (disjoint_iff_inf_le.1 (R.disjoint w v hn))))
  have hSome' : f s = some v := by
    change (if h : s ∈ S then some (Classical.choose (hS s h)) else none) = some v
    rw [dite_eq_left hs]
    exact congrArg some he
  exact ⟨r,hrq,⟨s,hSome'⟩,(condition_le_iff _ _).1 (condition_mono hrs)⟩

/-- Exact small-forcing bound on the ordinal-name labels used by the
one-host common-condition descent. Zero partition entries are valid. -/
theorem ordinalDecision_card_le_of_small {t ε : Cardinal.{u}}
    (hω : ℵ₀ ≤ t) (hP : #P = ε) (hPow : t ^ ε = t) :
    #(OrdinalDecision B t.ord) ≤ t := by
  classical
  choose f hf using fun R : OrdinalDecision B t.ord => ordinalDecision_conditionCode R
  have hInj : Function.Injective f := by
    intro R S h
    cases R with
    | mk A hTotal hDis =>
      cases S with
      | mk C hTot hDi =>
        have he : A = C := by
          funext v
          exact (hf ⟨A,hTotal,hDis⟩ v).trans (h.symm ▸ (hf ⟨C,hTot,hDi⟩ v).symm)
        subst C
        rfl
  refine (mk_le_of_injective hInj).trans ?_
  simp only [mk_arrow,Cardinal.lift_id,mk_option,mk_ord_toType,hP,
    add_eq_left hω (one_lt_aleph0.le.trans hω),hPow,le_rfl]

end EastonGround

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name

variable {P V J : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

structure BooleanSimpleGraph (D : Type u) (V : Type u) [CompleteBooleanAlgebra D] where
  bit : V → V → D
  symm : ∀ x y, bit x y = bit y x
  loopless : ∀ x, bit x x = ⊥

def BooleanSimpleGraph.checkGraph (G : SimpleGraph V) : BooleanSimpleGraph B V := by
  classical
  refine ⟨fun x y => if G.Adj x y then ⊤ else ⊥,?_,?_⟩
  · intro x y
    rw [show G.Adj x y ↔ G.Adj y x from G.adj_comm x y]
  · intro x
    exact ite_eq_right (G.loopless.irrefl x)

def ProofRoster (V : Type u) (L : V → PSet.{u}) : PSet.{u} :=
  .mk V L

def BooleanSimpleGraph.readGraph (H : BooleanSimpleGraph B V) (L : V → PSet.{u}) : N :=
  graphMatrix L H.bit

theorem maskedWeightedRoster_context {X : Type u} (F : X → N)
    (R S : X → B) (c : B) (h : ∀ x, c ⊓ R x = c ⊓ S x) :
    c ≤ beq (.sup X F R) (.sup X F S) := by
  apply ext_le
  · intro w
    change c ⊓ (⨆ j : X, R j ⊓ beq w (F j)) ≤ ⨆ j : X, S j ⊓ beq w (F j)
    rw [inf_iSup_eq]
    apply iSup_le
    intro j
    rw [← inf_assoc,h j,inf_assoc]
    exact inf_le_right.trans (le_iSup (fun i => S i ⊓ beq w (F i)) j)
  · intro w
    change c ⊓ (⨆ j : X, S j ⊓ beq w (F j)) ≤ ⨆ j : X, R j ⊓ beq w (F j)
    rw [inf_iSup_eq]
    apply iSup_le
    intro j
    rw [← inf_assoc,← h j,inf_assoc]
    exact inf_le_right.trans (le_iSup (fun i => R i ⊓ beq w (F i)) j)

/-- Every actual named graph below its truth context is represented
by a Boolean simple graph on the very same check-labeled vertices.
Only the unused region is filled by the empty graph. -/
theorem normalizeActualGraph_in_context (L : V → PSet.{u}) (X : N) (c : B)
    (hDom : c ≤ sub X (check (groundPairs L)))
    (hSym : ∀ x y, c ⊓ mem (pair (check (L x)) (check (L y))) X =
      c ⊓ mem (pair (check (L y)) (check (L x))) X)
    (hLoop : ∀ x, c ⊓ mem (pair (check (L x)) (check (L x))) X = ⊥) :
    ∃ G : BooleanSimpleGraph B V, c ≤ beq X (G.readGraph L) ∧
      ∀ x y, G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X := by
  let R (x y : V) := mem (pair (check (L x)) (check (L y))) X
  let G : BooleanSimpleGraph B V := ⟨fun x y => c ⊓ R x y,hSym,hLoop⟩
  refine ⟨G,?_,fun _ _ => rfl⟩
  have h1 := normalize_graph L hDom
  have h2 : c ≤ beq (graphMatrix L R) (G.readGraph L) := by
    exact maskedWeightedRoster_context _ _ _ c (fun _ => by rw [← inf_assoc,inf_idem])
  exact (le_inf h1 h2).trans (beq_trans _ _ _)

def conditionGraph (D : BooleanSimpleGraph B V) : SimpleGraph (P × V) where
  Adj := originalConditionGuest D.bit
  symm := ⟨fun {s t} h => ⟨h.1.symm,by rw [← h.1,D.symm]; exact h.2⟩⟩
  loopless := ⟨fun s h => by
    have hf := h.2
    rw [D.loopless] at hf
    exact roSet_bot s.1 ((condition_le_iff _ _).1 hf)⟩

def BooleanSimpleGraph.tupleHost (H : SimpleGraph V) : BooleanSimpleGraph B (P → V) where
  bit := universalTupleTruth H.Adj
  symm := fun x y => by
    unfold universalTupleTruth
    have h : {p | H.Adj (x p) (y p)} = {p | H.Adj (y p) (x p)} := by
      ext p
      exact H.adj_comm _ _
    change (⨆ p : {p | H.Adj (x p) (y p)}, condition p.val) =
      ⨆ p : {p | H.Adj (y p) (x p)}, condition p.val
    rw [h]
  loopless := fun x => by
    apply bot_unique
    exact iSup_le (fun p => (H.loopless.irrefl _ p.property).elim)

def BooleanSimpleGraph.relabel {W : Type u} (H : BooleanSimpleGraph B W) (f : V → W) :
    BooleanSimpleGraph B V :=
  ⟨fun x y => H.bit (f x) (f y),fun x y => H.symm (f x) (f y),fun x => H.loopless (f x)⟩

/-- Fixed actual name-assignment form of a local induced embedding.
The individual names are not required to be constant on the chosen
condition. -/
def LocalNamedEmbedding (L : V → PSet.{u}) (p : P)
    (F H : BooleanSimpleGraph B V) (Z : V → N) : Prop :=
  (∀ x, condition p ≤ mem (Z x) (check (ProofRoster V L))) ∧
  (∀ x y, x ≠ y → condition p ≤ (beq (Z x) (Z y))ᶜ) ∧
  ∀ x y, condition p ⊓ F.bit x y =
    condition p ⊓ mem (pair (Z x) (Z y)) (H.readGraph L)

/-- Validity value of all functions on the actual check domain.
The outer cover quantifier ranges over arbitrary genuine collections
of W-name values, not ground ordinal representatives. -/
def namedEmbeddingValue (L : V → PSet.{u}) (F H : BooleanSimpleGraph B V)
    (Z : V → N) : B :=
  (⨅ x, mem (Z x) (check (ProofRoster V L))) ⊓
  (⨅ x : V, ⨅ y : {y : V // x ≠ y}, (beq (Z x) (Z y.val))ᶜ) ⊓
    (⨅ x, ⨅ y, (F.bit x y ⇨ mem (pair (Z x) (Z y)) (H.readGraph L)) ⊓
      (mem (pair (Z x) (Z y)) (H.readGraph L) ⇨ F.bit x y))

theorem localNamedEmbedding_iff_truth (L : V → PSet.{u}) (p : P)
    (F H : BooleanSimpleGraph B V) (Z : V → N) :
    LocalNamedEmbedding L p F H Z ↔ condition p ≤ namedEmbeddingValue L F H Z := by
  constructor
  · rintro ⟨hV,hI,hSign⟩
    unfold namedEmbeddingValue
    apply le_inf
    · exact le_inf (le_iInf hV) (le_iInf (fun x => le_iInf (fun y => hI x y.val y.property)))
    · apply le_iInf
      intro x
      apply le_iInf
      intro y
      apply le_inf <;> rw [le_himp_iff]
      · rw [hSign x y]; exact inf_le_right
      · rw [← hSign x y]; exact inf_le_right
  · intro h
    unfold namedEmbeddingValue at h
    have hI : condition p ≤ ⨅ x : V,
        ⨅ y : {y : V // x ≠ y}, (beq (Z x) (Z y.val))ᶜ :=
      h.trans (inf_le_left.trans inf_le_right)
    refine ⟨fun x => (h.trans inf_le_left).trans (inf_le_left.trans (iInf_le _ x)),
      ?_,?_⟩
    · intro x y hxy
      have hx := hI.trans (iInf_le (fun x : V =>
        ⨅ z : {z : V // x ≠ z}, (beq (Z x) (Z z.val))ᶜ) x)
      exact hx.trans (iInf_le (fun z : {z : V // x ≠ z} => (beq (Z x) (Z z.val))ᶜ) ⟨y,hxy⟩)
    intro x y
    let T (a b : V) := (F.bit a b ⇨ mem (pair (Z a) (Z b)) (H.readGraph L)) ⊓
      (mem (pair (Z a) (Z b)) (H.readGraph L) ⇨ F.bit a b)
    have hT : condition p ≤ ⨅ a, ⨅ b, T a b := h.trans inf_le_right
    have hs : condition p ≤ T x y :=
      (hT.trans (iInf_le (fun a => ⨅ b, T a b) x)).trans (iInf_le (T x) y)
    exact le_antisymm (le_inf inf_le_left (le_himp_iff.1 (hs.trans inf_le_left)))
      (le_inf inf_le_left (le_himp_iff.1 (hs.trans inf_le_right)))

/-- Read the covering sentence on a fixed actual roster at any
condition. Refining the condition to read one host index and all
ordinal-name images is justified by the Boolean suprema. -/
theorem family_namedCover_below_iff (L : V → PSet.{u})
    (H : J → BooleanSimpleGraph B V) (p₀ : P) :
    (∀ F : BooleanSimpleGraph B V, ∀ p ≤ p₀,
      ∃ q ≤ p, ∃ j : J, ∃ Z : V → N, LocalNamedEmbedding L q F (H j) Z) ↔
    condition p₀ ≤ ⨅ F : BooleanSimpleGraph B V, ⨆ j : J, ⨆ Z : V → N,
      namedEmbeddingValue L F (H j) Z := by
  constructor
  · intro h
    apply le_iInf
    intro F
    rw [condition_le_iff]
    apply (roSet_iSup_any _ _).2
    intro p hp
    obtain ⟨q,hq,j,Z,hZ⟩ := h F p hp
    refine ⟨q,hq,j,(condition_le_iff _ _).1 ?_⟩
    exact ((localNamedEmbedding_iff_truth L q F (H j) Z).1 hZ).trans
      (le_iSup (fun Y : V → N => namedEmbeddingValue L F (H j) Y) Z)
  · intro h F p hp
    have ht := ((condition_mono hp).trans h).trans (iInf_le _ F)
    obtain ⟨q,hq,j,hj⟩ := condition_choose ht
    obtain ⟨r,hr,Z,hZ⟩ := condition_choose hj
    exact ⟨r,hr.trans hq,j,Z,(localNamedEmbedding_iff_truth L r F (H j) Z).2 hZ⟩

def FixedGroundCover (V J : Type u) : Prop :=
  ∃ H : J → SimpleGraph V, ∀ F : SimpleGraph V, ∃ j, Nonempty (F ↪g H j)

/-- On every condition, the Boolean family can cover every actual
guest graph name after refining and deciding one roster position.
This is not a family of forced-constant guest graphs. -/
def FixedBooleanCover (L : V → PSet.{u}) (J : Type u) : Prop :=
  ∃ H : J → BooleanSimpleGraph B V, ∀ F : BooleanSimpleGraph B V, ∀ p : P,
    ∃ q ≤ p, ∃ j : J, ∃ Z : V → N, LocalNamedEmbedding L q F (H j) Z

def BelowBooleanCover (L : V → PSet.{u}) (J : Type u) (p₀ : P) : Prop :=
  ∃ H : J → BooleanSimpleGraph B V, ∀ F : BooleanSimpleGraph B V, ∀ p ≤ p₀,
    ∃ q ≤ p, ∃ j : J, ∃ Z : V → N, LocalNamedEmbedding L q F (H j) Z

theorem fixedBooleanCover_below (L : V → PSet.{u}) (p₀ : P)
    (h : FixedBooleanCover (P := P) L J) : BelowBooleanCover L J p₀ := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H,fun F p _ => hH F p⟩

/-- The normalized Boolean graph domain accepts every actual
W-name for a graph, including a graph known to be well typed only
below the current condition. -/
theorem belowBooleanCover_actualNamedGraph
    (L : V → PSet.{u}) (H : J → BooleanSimpleGraph B V) (p₀ : P)
    (h : ∀ F : BooleanSimpleGraph B V, ∀ p ≤ p₀,
      ∃ q ≤ p, ∃ j : J, ∃ Z : V → N, LocalNamedEmbedding L q F (H j) Z)
    (X : N) (p : P) (hp : p ≤ p₀)
    (hDom : condition p ≤ sub X (check (groundPairs L)))
    (hSym : ∀ x y, condition p ⊓ mem (pair (check (L x)) (check (L y))) X =
      condition p ⊓ mem (pair (check (L y)) (check (L x))) X)
    (hLoop : ∀ x, condition p ⊓ mem (pair (check (L x)) (check (L x))) X = ⊥) :
    ∃ q ≤ p, ∃ j : J, ∃ Z : V → N,
      (∀ x, condition q ≤ mem (Z x) (check (ProofRoster V L))) ∧
      (∀ x y, x ≠ y → condition q ≤ (beq (Z x) (Z y))ᶜ) ∧
      ∀ x y, condition q ⊓ mem (pair (check (L x)) (check (L y))) X =
        condition q ⊓ mem (pair (Z x) (Z y)) ((H j).readGraph L) := by
  obtain ⟨F,_,hF⟩ := normalizeActualGraph_in_context L X (condition p) hDom hSym hLoop
  obtain ⟨q,hq,j,Z,hV,hI,hE⟩ := h F p hp
  exact ⟨q,hq,j,Z,hV,hI,fun x y => by
    have he := hE x y
    rw [hF x y,← inf_assoc,inf_eq_left.2 (condition_mono hq)] at he
    exact he⟩

theorem localNamedEmbedding_check (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y) (p : P)
    (F H : BooleanSimpleGraph B V) (e : V ↪ V)
    (he : ∀ x y, H.bit (e x) (e y) = F.bit x y) :
    LocalNamedEmbedding L p F H (fun x => check (L (e x))) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro x
    unfold ProofRoster
    rw [check_mem_exact,ite_eq_left (PSet.Mem.mk L (e x))]
    exact le_top
  · intro x y h
    have hn : ¬PSet.Equiv (L (e x)) (L (e y)) := fun eq => h (e.injective (hL _ _ eq))
    rw [check_beq,ite_eq_right hn,compl_bot]
    exact le_top
  · intro x y
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read _ hL,he]

theorem fixedGroundCover_ascent [Nonempty P] (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hSmall : #(P × V) ≤ #V) (hTuple : #(P → V) = #V)
    (h : FixedGroundCover V J) :
    FixedBooleanCover (P := P) L J := by
  classical
  obtain ⟨pad⟩ := (Cardinal.le_def _ _).1 hSmall
  obtain ⟨T⟩ := Cardinal.eq.1 hTuple
  obtain ⟨U,hU⟩ := h
  let H (j : J) : BooleanSimpleGraph B V := ((BooleanSimpleGraph.tupleHost (P := P) (U j)).relabel T.symm)
  refine ⟨H,?_⟩
  intro F p
  obtain ⟨j,⟨g⟩⟩ := hU ((conditionGraph F).map pad)
  let e : P × V ↪ V := pad.trans g.toEmbedding
  have hE (s t : P × V) :
      (U j).Adj (e s) (e t) ↔ originalConditionGuest F.bit s t :=
    (g.map_adj_iff.trans SimpleGraph.map_adj_apply)
  let f : V ↪ V := ⟨fun x => T (conditionTuple e x),
    fun _ _ he => conditionTuple_inj e (T.injective he)⟩
  have hf (x y : V) : (H j).bit (f x) (f y) = F.bit x y := by
    change universalTupleTruth (U j).Adj (T.symm (T (conditionTuple e x)))
      (T.symm (T (conditionTuple e y))) = _
    simp only [Equiv.symm_apply_apply]
    exact smallForcing_actualTupleRead F.bit _ e hE x y
  exact ⟨p,le_rfl,j,fun x => check (L (f x)),localNamedEmbedding_check L hL p F (H j) f hf⟩

def partitionHost {d : Ordinal.{u}} (H : N) : SimpleGraph (P × OrdinalDecision B d) where
  Adj := conditionPartitionGraph H
  symm := ⟨fun {_ _} h => ⟨h.1.symm,h.2.1.symm,by rw [← h.2.1]; exact h.2.2.2,
    by rw [← h.2.1]; exact h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem fixedBooleanCover_descent_below {d : Ordinal.{u}} (d₀ : d.ToType)
    (hSmall : #(P × OrdinalDecision B d) ≤ #d.ToType) (p₀ : P)
    (h : BelowBooleanCover (ordLabel d) J p₀) : FixedGroundCover d.ToType J := by
  classical
  obtain ⟨pad⟩ := (Cardinal.le_def _ _).1 hSmall
  obtain ⟨H,hH⟩ := h
  let E (j : J) : N := (H j).readGraph (ordLabel d)
  let U (j : J) : SimpleGraph d.ToType := (partitionHost (d := d) (E j)).map pad
  refine ⟨U,?_⟩
  intro F
  obtain ⟨q,_,j,Z,hZ,hInj,hBits⟩ := hH (BooleanSimpleGraph.checkGraph F) p₀ le_rfl
  have hPos (x y : d.ToType) (hxy : F.Adj x y) :
      condition q ≤ mem (pair (Z x) (Z y)) (E j) := by
    have h := hBits x y
    change condition q ⊓ (if F.Adj x y then ⊤ else ⊥) =
      condition q ⊓ mem (pair (Z x) (Z y)) (E j) at h
    rw [ite_eq_left hxy,inf_top_eq] at h
    exact h.trans_le inf_le_right
  have hNeg (x y : d.ToType) (hxy : ¬F.Adj x y) :
      condition q ≤ (mem (pair (Z x) (Z y)) (E j))ᶜ := by
    have h := hBits x y
    change condition q ⊓ (if F.Adj x y then ⊤ else ⊥) =
      condition q ⊓ mem (pair (Z x) (Z y)) (E j) at h
    rw [ite_eq_right hxy,inf_bot_eq] at h
    exact le_compl_iff_disjoint_right.2 (disjoint_iff.2 h.symm)
  have hOrd : ProofRoster d.ToType (ordLabel d) = ordPreset d := by
    rw [ordPreset]
    rfl
  have hZ' (x : d.ToType) : condition q ≤ mem (Z x) (check (ordPreset d)) := by
    simpa only [hOrd] using hZ x
  obtain ⟨f,hf⟩ := smallForcing_commonCondition_descent d₀ F.Adj
    (fun x y h => (F.adj_comm x y).1 h) (fun x => F.loopless.irrefl x)
    (E j) q Z hZ' hInj hPos hNeg
  refine ⟨j,⟨{ toEmbedding := f.trans pad, map_rel_iff' := ?_ }⟩⟩
  intro x y
  exact SimpleGraph.map_adj_apply.trans (hf x y)

/-- Padding does not replace the unlabelled scope by an easier
inhabited domain. Any ground graph with at most t vertices retains
its literal induced adjacency and nonadjacency. -/
theorem fixedGroundCover_iff_padded :
    FixedGroundCover V J ↔ ∃ H : J → SimpleGraph V,
      ∀ (X : Type u), #X ≤ #V → ∀ F : SimpleGraph X, ∃ j, Nonempty (F ↪g H j) := by
  constructor
  · intro h
    obtain ⟨H,hh⟩ := h
    refine ⟨H,fun X h F => ?_⟩
    obtain ⟨pad⟩ := (Cardinal.le_def X V).1 h
    obtain ⟨j,⟨g⟩⟩ := hh (F.map pad)
    refine ⟨j,⟨{ toEmbedding := pad.trans g.toEmbedding, map_rel_iff' := ?_ }⟩⟩
    intro x y
    exact g.map_adj_iff.trans SimpleGraph.map_adj_apply
  · rintro ⟨H,h⟩
    exact ⟨H,fun F => h V le_rfl F⟩

theorem smallForcing_fixedCover_iff [Nonempty P] {t ε : Cardinal.{u}}
    (hω : ℵ₀ ≤ t) (hε : ε ≤ t) (hP : #P = ε) (hPow : t ^ ε = t) :
    FixedGroundCover t.ord.ToType J ↔ FixedBooleanCover (P := P) (ordLabel t.ord) J := by
  have hV : #t.ord.ToType = t := mk_ord_toType t
  have hSmall : #(P × t.ord.ToType) ≤ #t.ord.ToType := by
    simp only [mk_prod,Cardinal.lift_id,hP,hV]
    exact (mul_le_max _ _).trans (max_le (max_le hε le_rfl) hω)
  have hTuple : #(P → t.ord.ToType) = #t.ord.ToType := by
    simp only [mk_arrow,Cardinal.lift_id,hP,hV,hPow]
  have hDec : #(P × OrdinalDecision B t.ord) ≤ #t.ord.ToType := by
    simp only [mk_prod,Cardinal.lift_id,hP,hV]
    exact (mul_le_max _ _).trans (max_le (max_le hε (ordinalDecision_card_le_of_small hω hP hPow)) hω)
  have hne : Nonempty t.ord.ToType :=
    Cardinal.mk_ne_zero_iff.1 (hV.trans_ne (aleph0_pos.trans_le hω).ne')
  exact ⟨fixedGroundCover_ascent (ordLabel t.ord) (ordLabel_inj t.ord) hSmall hTuple,
    fun h => fixedBooleanCover_descent_below (Classical.choice hne) hDec
      (Classical.choice inferInstance) (fixedBooleanCover_below _ _ h)⟩

def groundHostNumber (V : Type u) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ FixedGroundCover V J}

theorem groundHostNumber_attained (V : Type u) :
    ∃ J : Type u, #J = groundHostNumber V ∧ FixedGroundCover V J := by
  have h : {k : Cardinal.{u} | ∃ J : Type u, #J = k ∧ FixedGroundCover V J}.Nonempty :=
    ⟨#(SimpleGraph V),SimpleGraph V,rfl,fun G => G,fun F => ⟨F,⟨SimpleGraph.Embedding.refl (G := F)⟩⟩⟩
  exact csInf_mem h

theorem groundHostNumber_pos (V : Type u) : 1 ≤ groundHostNumber V := by
  obtain ⟨J,hJ,⟨H,hH⟩⟩ := groundHostNumber_attained V
  obtain ⟨j,_⟩ := hH (⊥ : SimpleGraph V)
  have hne : #J ≠ 0 := Cardinal.mk_ne_zero_iff.2 ⟨j⟩
  exact Cardinal.one_le_iff_ne_zero.2 (hJ ▸ hne)

theorem fixedGroundCover_pool_one (hV : ℵ₀ ≤ #V) (hJ : #J ≤ #V)
    (h : FixedGroundCover V J) : FixedGroundCover V PUnit.{u+1} := by
  classical
  obtain ⟨H,hH⟩ := h
  let pool : SimpleGraph (J × V) :=
    { Adj := fun p q => p.1 = q.1 ∧ (H p.1).Adj p.2 q.2
      symm := ⟨fun {p q} h => ⟨h.1.symm,by rw [← h.1]; exact ((H p.1).adj_comm _ _).1 h.2⟩⟩
      loopless := ⟨fun q h => (H q.1).loopless.irrefl _ h.2⟩ }
  have hSize : #(J × V) ≤ #V := by
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_max _ _).trans (max_le (max_le hJ le_rfl) hV)
  obtain ⟨pad⟩ := (Cardinal.le_def _ _).1 hSize
  refine ⟨fun _ => pool.map pad,fun F => ?_⟩
  obtain ⟨j,⟨e⟩⟩ := hH F
  let includeJ : V ↪ J × V := ⟨fun x => (j,x),fun _ _ h => congrArg Prod.snd h⟩
  refine ⟨PUnit.unit,⟨{ toEmbedding := (e.toEmbedding.trans includeJ).trans pad
                        map_rel_iff' := ?_ }⟩⟩
  intro x y
  exact SimpleGraph.map_adj_apply.trans ((and_iff_right rfl).trans e.map_adj_iff)

/-- Pooling small host families preserves the literal ground number
relevant in the printed comparison. -/
theorem groundHostNumber_eq_one_of_le (hV : ℵ₀ ≤ #V) (h : groundHostNumber V ≤ #V) :
    groundHostNumber V = 1 := by
  obtain ⟨J,hJ,hC⟩ := groundHostNumber_attained V
  have hOne := fixedGroundCover_pool_one hV (hJ.trans_le h) hC
  apply le_antisymm _ (groundHostNumber_pos V)
  apply csInf_le'
  exact ⟨PUnit.{u+1},Cardinal.mk_punit,hOne⟩

def interpretedHostNumberOnCheckRoster (L : V → PSet.{u}) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ FixedBooleanCover (P := P) L J}

/-- Equality for all ground index sizes at once. The Boolean side
uses all actual checked-domain graph names, normalized at their
existing adjacency truth values, and covers beneath every condition. -/
theorem smallForcing_exact_hostNumber [Nonempty P] {t ε : Cardinal.{u}}
    (hω : ℵ₀ ≤ t) (hε : ε ≤ t) (hP : #P = ε) (hPow : t ^ ε = t) :
    interpretedHostNumberOnCheckRoster (P := P) (ordLabel t.ord) = groundHostNumber t.ord.ToType := by
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨J,hJ,h⟩
    exact ⟨J,hJ,(smallForcing_fixedCover_iff hω hε hP hPow).2 h⟩
  · rintro ⟨J,hJ,h⟩
    exact ⟨J,hJ,(smallForcing_fixedCover_iff hω hε hP hPow).1 h⟩

theorem smallForcing_fixedCover_below_iff {t ε : Cardinal.{u}}
    (hω : ℵ₀ ≤ t) (hε : ε ≤ t) (hP : #P = ε) (hPow : t ^ ε = t) (p₀ : P) :
    FixedGroundCover t.ord.ToType J ↔ BelowBooleanCover (ordLabel t.ord) J p₀ := by
  let _ : Nonempty P := ⟨p₀⟩
  have hV : #t.ord.ToType = t := mk_ord_toType t
  have hDec : #(P × OrdinalDecision B t.ord) ≤ #t.ord.ToType := by
    simp only [mk_prod,Cardinal.lift_id,hP,hV]
    exact (mul_le_max _ _).trans (max_le (max_le hε (ordinalDecision_card_le_of_small hω hP hPow)) hω)
  have hne : Nonempty t.ord.ToType :=
    Cardinal.mk_ne_zero_iff.1 (hV.trans_ne (aleph0_pos.trans_le hω).ne')
  exact ⟨fun h => fixedBooleanCover_below _ p₀
      ((smallForcing_fixedCover_iff hω hε hP hPow).1 h),
    fixedBooleanCover_descent_below (Classical.choice hne) hDec p₀⟩

def namedLocalHostNumber (L : V → PSet.{u}) (p₀ : P) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ BelowBooleanCover L J p₀}

theorem smallForcing_exact_local_hostNumber {t ε : Cardinal.{u}}
    (hω : ℵ₀ ≤ t) (hε : ε ≤ t) (hP : #P = ε) (hPow : t ^ ε = t) (p₀ : P) :
    namedLocalHostNumber (ordLabel t.ord) p₀ = groundHostNumber t.ord.ToType := by
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨J,hJ,h⟩
    exact ⟨J,hJ,(smallForcing_fixedCover_below_iff hω hε hP hPow p₀).2 h⟩
  · rintro ⟨J,hJ,h⟩
    exact ⟨J,hJ,(smallForcing_fixedCover_below_iff hω hε hP hPow p₀).1 h⟩

end EastonGround

namespace EastonBV
open Set Order Cardinal Ordinal Name

variable {B : Type u} [CompleteBooleanAlgebra B]

theorem checkedOrdinalLabel_mem_larger {a b : Ordinal.{u}} (hab : a ≤ b)
    (i : a.ToType) : mem (check (ordLabel a i) : Name B) (check (ordPreset b)) = ⊤ := by
  classical
  have hi : ordLabel a i ∈ ordPreset b :=
    ordPreset_mem_of_lt (i.toOrd.property.trans_le hab)
  rw [check_mem_exact,ite_eq_left hi]

theorem checkedOrdinal_sub_of_le {a b : Ordinal.{u}} (hab : a ≤ b) :
    sub (check (ordPreset a) : Name B) (check (ordPreset b)) = ⊤ := by
  rw [check_ordPreset a]
  apply top_unique
  apply le_iInf
  intro i
  change a.ToType at i
  change (⊤ : B) ≤ ⊤ ⇨ mem (check (ordLabel a i)) (check (ordPreset b))
  rw [top_himp,checkedOrdinalLabel_mem_larger hab i]

theorem bankFunctionTruth_mono_codomain {A A' J G : Name B} (h : sub A' A = ⊤) :
    SetFormula.bankFunctionTruth A J G ≤ SetFormula.bankFunctionTruth A' J G := by
  have hM (x : Name B) : mem x A' ≤ mem x A := by
    have hp := mem_congr_set (z := x) (le_refl (sub A' A))
    rwa [h,top_inf_eq] at hp
  unfold SetFormula.bankFunctionTruth
  apply iInf_mono
  intro i
  apply himp_le_himp le_rfl
  apply iInf_mono
  intro v
  apply himp_le_himp (hM v)
  apply iInf_mono
  intro w
  exact himp_le_himp (hM w) le_rfl

/-- Surjectivity to the larger checked ordinal implies the same
actual graph is cofinal as a partial graph on the smaller checked
limit ordinal. No ground values of the name are assumed. -/
theorem coverage_forces_cofinalCheckedOrdinal {a b d : Ordinal.{u}} (hab : a ≤ b)
    [NoMaxOrder a.ToType] (G : Name B) :
    SetFormula.bankCoverageTruth (check (ordPreset b)) (check (ordPreset d)) G ≤
      cofinalGraphTruth (check (ordPreset a)) (check (ordPreset d)) G := by
  rw [checkedCofinalGraphTruth]
  apply le_iInf
  intro z
  obtain ⟨v,hv⟩ := exists_gt z
  let vt : Name B := check (ordLabel a v)
  have h0 := iInf_le
    (fun x : Name B => mem x (check (ordPreset b)) ⇨
      ⨆ i : Name B, mem i (check (ordPreset d)) ⊓ mem (pair i x) G) vt
  rw [show mem vt (check (ordPreset b)) = ⊤ from checkedOrdinalLabel_mem_larger hab v,
    top_himp] at h0
  change _ ≤ allNameSome (check (ordPreset d)) (fun i => mem (pair i vt) G) at h0
  rw [allNameSome_checkOrdinal _ _ (predicate_graph G vt)] at h0
  exact h0.trans (iSup_le (fun i => le_iSup_of_le i
    (le_iSup (fun w : Ioi z => checkedGraphRead d a G i w.val) ⟨v,hv⟩)))

end EastonBV

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name

variable {P : Type u} [Preorder P]

/-- Preservation of an arbitrary old infinite cardinal follows
from the actual no-short-cofinal-graph property at old regular
targets. The original name for the collapse is left unchanged. -/
theorem noInfiniteCardinalCollapse_of_regularCofinalGraph
    (hP : ∀ {ρ ψ : Cardinal.{u}}, ψ.IsRegular → ρ < ψ →
      Protects P (DeltaCount.Stage ψ) ρ)
    {d : Ordinal.{u}} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hd : d < κ.ord)
    (F : Name (PosetRO P)) :
    (SetFormula.bankFunctionTruth (check (ordPreset κ.ord)) (check (ordPreset d)) F ⊓
      SetFormula.bankCoverageTruth (check (ordPreset κ.ord)) (check (ordPreset d)) F) = ⊥ := by
  let d₀ := #d.ToType
  have hdκ : d₀ < κ := by simpa only [d₀,mk_toType,lt_ord] using hd
  obtain ⟨ψ,hψ,hdψ,hψκ⟩ : ∃ ψ : Cardinal.{u}, ψ.IsRegular ∧ d₀ < ψ ∧ ψ ≤ κ := by
    by_cases h : ℵ₀ ≤ d₀
    · exact ⟨succ d₀,isRegular_succ h,lt_succ _,succ_le_of_lt hdκ⟩
    · exact ⟨ℵ₀,isRegular_aleph0,lt_of_not_ge h,hκ⟩
  let _ : NoMaxOrder ψ.ord.ToType := Cardinal.noMaxOrder hψ.aleph0_le
  have hle : ψ.ord ≤ κ.ord := Cardinal.ord_le_ord.2 hψκ
  have hF := bankFunctionTruth_mono_codomain (J := (check (ordPreset d) : Name (PosetRO P)))
    (G := F) (checkedOrdinal_sub_of_le hle)
  have hCov := coverage_forces_cofinalCheckedOrdinal (d := d) hle F
  apply bot_unique
  apply (inf_le_inf hF hCov).trans
  exact ((hP hψ hdψ).actualCofinalGraph le_rfl
    (Classical.choice (stage_nonempty_of_regular hψ)) F).le

end EastonGround

universe w

namespace EastonBV
open Set Order Cardinal Ordinal Name
variable {B : Type u} [CompleteBooleanAlgebra B]

private theorem predicate_constant (c : B) : ∀ x y : Name B, beq x y ⊓ c ≤ c :=
  fun _ _ => inf_le_right

private theorem predicate_sup' {F H : Name B → B}
    (hF : ∀ x y, beq x y ⊓ F x ≤ F y) (hH : ∀ x y, beq x y ⊓ H x ≤ H y) :
    ∀ x y, beq x y ⊓ (F x ⊔ H x) ≤ F y ⊔ H y := by
  intro x y
  rw [inf_sup_left]
  exact sup_le ((hF x y).trans le_sup_left) ((hH x y).trans le_sup_right)

private theorem predicate_himp' {F H : Name B → B}
    (hF : ∀ x y, beq x y ⊓ F x ≤ F y) (hH : ∀ x y, beq x y ⊓ H x ≤ H y) :
    ∀ x y, beq x y ⊓ (F x ⇨ H x) ≤ F y ⇨ H y := by
  simpa only [himp_eq] using predicate_sup' hH (predicate_compl hF)

private theorem predicate_iInf_any' {I : Sort w} {F : I → Name B → B}
    (hF : ∀ i x y, beq x y ⊓ F i x ≤ F i y) :
    ∀ x y, beq x y ⊓ (⨅ i, F i x) ≤ ⨅ i, F i y := by
  intro a b
  exact le_iInf (fun j => (inf_le_inf_left _ (iInf_le _ j)).trans (hF j a b))

private theorem predicate_iSup_any' {I : Sort w} {F : I → Name B → B}
    (hF : ∀ i x y, beq x y ⊓ F i x ≤ F i y) :
    ∀ x y, beq x y ⊓ (⨆ i, F i x) ≤ ⨆ i, F i y := by
  intro a b
  rw [inf_iSup_eq]
  exact iSup_mono (fun j => hF j a b)

private theorem predicate_mem_right (a : Name B) :
    ∀ x y : Name B, beq x y ⊓ mem a x ≤ mem a y := by
  intro x y
  have h : beq x y ≤ sub x y := by rw [beq_iff]; exact inf_le_left
  exact mem_congr_set h

theorem functionalGraph_domain_congr (A G : Name B) :
    ∀ x y : Name B, beq x y ⊓ SetFormula.bankFunctionTruth A x G ≤ SetFormula.bankFunctionTruth A y G := by
  unfold SetFormula.bankFunctionTruth
  exact predicate_iInf_any' (fun i => predicate_himp' (predicate_mem_right i) (predicate_constant _))

theorem coversGraph_domain_congr (A G : Name B) :
    ∀ x y : Name B, beq x y ⊓ SetFormula.bankCoverageTruth A x G ≤ SetFormula.bankCoverageTruth A y G := by
  unfold SetFormula.bankCoverageTruth
  exact predicate_iInf_any' (fun a => predicate_himp' (predicate_constant _)
    (predicate_iSup_any' (fun i => predicate_inf (predicate_mem_right i) (predicate_constant _))))

theorem cofinalGraph_domain_congr (A G : Name B) :
    ∀ x y : Name B, beq x y ⊓ cofinalGraphTruth A x G ≤ cofinalGraphTruth A y G := by
  unfold cofinalGraphTruth allNameAll allNameSome
  exact predicate_iInf_any' (fun a => predicate_himp' (predicate_constant _)
    (predicate_iSup_any' (fun i => predicate_inf (predicate_mem_right i) (predicate_constant _))))

/-- Literal actual-name existential: some ordinal in the checked
cardinal admits a surjection onto that cardinal. -/
def cardinalCollapseTruth (κ : Cardinal.{u}) : B :=
  let A : Name B := check (ordPreset κ.ord)
  allNameSome A (fun J => ⨆ G : Name B,
    SetFormula.bankFunctionTruth A J G ⊓ SetFormula.bankCoverageTruth A J G)

/-- Literal actual-name existential: some ordinal below the recorded
old cofinality admits a cofinal map to the checked limit ordinal. -/
def ordinalCofinalityDropTruth (a : Ordinal.{u}) : B :=
  let A : Name B := check (ordPreset a)
  allNameSome (check (ordPreset a.cof.ord)) (fun J => ⨆ G : Name B,
    SetFormula.bankFunctionTruth A J G ⊓ cofinalGraphTruth A J G)


end EastonBV

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name

variable {P V : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

def assignedPairRead (L : V → PSet.{u}) (E : N) (x : V) (z : N) : B :=
  mem (pair (check (L x)) z) E

/-- Actual relation-name encoding of the induced map, read at every
element of the checked domain and all possible vertex value names.
All nontrivial tests are local Boolean truths. -/
structure LocalActualEmbeddingTruth (L : V → PSet.{u}) (c : B)
    (F H : BooleanSimpleGraph B V) (E : N) : Prop where
  total : ∀ x, c ≤ ⨆ z : N, mem z (check (ProofRoster V L)) ⊓ assignedPairRead L E x z
  fibre : ∀ x z w, (c ⊓ assignedPairRead L E x z) ⊓ assignedPairRead L E x w ≤ beq z w
  injective : ∀ x y, x ≠ y → ∀ z w,
    (c ⊓ assignedPairRead L E x z) ⊓ assignedPairRead L E y w ≤ (beq z w)ᶜ
  signs : ∀ x y z w,
    let c' := (c ⊓ assignedPairRead L E x z) ⊓ assignedPairRead L E y w
    c' ⊓ F.bit x y = c' ⊓ mem (pair z w) (H.readGraph L)

private theorem assignedPairRead_congr (L : V → PSet.{u}) (E : N) (x : V) :
    ∀ z w, beq z w ⊓ assignedPairRead L E x z ≤ assignedPairRead L E x w := by
  intro z w
  have h : beq z w ≤ beq (check (L x) : N) (check (L x)) := by rw [beq_refl]; exact le_top
  exact (inf_le_inf_right _ (pair_congr h le_rfl)).trans (mem_congr_item _ _ _)

theorem localActualEmbedding_to_assignment (L : V → PSet.{u}) (p : P)
    (F H : BooleanSimpleGraph B V) (E : N)
    (h : LocalActualEmbeddingTruth L (condition p) F H E) :
    ∃ Z : V → N, LocalNamedEmbedding L p F H Z := by
  have hx (x : V) : ∃ z : N, condition p ≤ mem z (check (ProofRoster V L)) ⊓ assignedPairRead L E x z := by
    obtain ⟨z,hz⟩ := maximum_name (fun z : N => mem z (check (ProofRoster V L)) ⊓ assignedPairRead L E x z)
      (predicate_inf (fun a b => mem_congr_item a b _) (assignedPairRead_congr L E x))
    exact ⟨z,(h.total x).trans_eq hz.symm⟩
  choose Z hZ using hx
  refine ⟨Z,fun x => (hZ x).trans inf_le_left,?_,?_⟩
  · intro x y hxy
    exact (le_inf (le_inf le_rfl ((hZ x).trans inf_le_right)) ((hZ y).trans inf_le_right)).trans
      (h.injective x y hxy (Z x) (Z y))
  · intro x y
    have hc : (condition p ⊓ assignedPairRead L E x (Z x)) ⊓ assignedPairRead L E y (Z y) =
        condition p := by rw [inf_eq_left.2 ((hZ x).trans inf_le_right),
          inf_eq_left.2 ((hZ y).trans inf_le_right)]
    simpa only [hc] using h.signs x y (Z x) (Z y)

theorem assignment_to_localActualEmbedding (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y) (p : P)
    (F H : BooleanSimpleGraph B V) (Z : V → N)
    (h : LocalNamedEmbedding L p F H Z) :
    LocalActualEmbeddingTruth L (condition p) F H (namedFamilyGraph L Z) := by
  obtain ⟨hV,hInj,hSign⟩ := h
  have hRead (x : V) (z : N) :
      assignedPairRead L (namedFamilyGraph L Z) x z = beq z (Z x) :=
    namedFamilyGraph_read L Z hL x z
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    apply le_iSup_of_le (Z x)
    rw [hRead,beq_refl,inf_top_eq]
    exact hV x
  · intro x z w
    rw [hRead,hRead]
    exact (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans (beq_symm _ _).le)).trans (beq_trans _ _ _)
  · intro x y hxy z w
    rw [hRead,hRead]
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    let c' := ((condition p ⊓ beq z (Z x)) ⊓ beq w (Z y)) ⊓ beq z w
    have hZX : c' ≤ beq (Z x) z :=
      (inf_le_left.trans (inf_le_left.trans inf_le_right)).trans (beq_symm _ _).le
    have hZW : c' ≤ beq z w := inf_le_right
    have hWY : c' ≤ beq w (Z y) := inf_le_left.trans inf_le_right
    have hXY : c' ≤ beq (Z x) (Z y) :=
      (le_inf ((le_inf hZX hZW).trans (beq_trans _ _ _)) hWY).trans (beq_trans _ _ _)
    have hC : c' ≤ condition p := inf_le_left.trans (inf_le_left.trans inf_le_left)
    exact (le_inf hXY (hC.trans (hInj x y hxy))).trans inf_compl_eq_bot.le
  · intro x y z w
    dsimp only
    rw [hRead,hRead]
    let c' := (condition p ⊓ beq z (Z x)) ⊓ beq w (Z y)
    have hc : c' ≤ condition p := inf_le_left.trans inf_le_left
    have hEq : c' ≤ beq (pair z w) (pair (Z x) (Z y)) := pair_congr
      (inf_le_left.trans inf_le_right) inf_le_right
    have hM : c' ⊓ mem (pair z w) (H.readGraph L) =
        c' ⊓ mem (pair (Z x) (Z y)) (H.readGraph L) := by
      apply le_antisymm
      · exact le_inf inf_le_left ((le_inf (inf_le_left.trans hEq) inf_le_right).trans (mem_congr_item _ _ _))
      · rw [beq_symm] at hEq
        exact le_inf inf_le_left ((le_inf (inf_le_left.trans hEq) inf_le_right).trans (mem_congr_item _ _ _))
    calc
      c' ⊓ F.bit x y = (c' ⊓ condition p) ⊓ F.bit x y := by rw [inf_eq_left.2 hc]
      _ = c' ⊓ (condition p ⊓ F.bit x y) := inf_assoc _ _ _
      _ = c' ⊓ (condition p ⊓ mem (pair (Z x) (Z y)) (H.readGraph L)) := by rw [hSign x y]
      _ = c' ⊓ mem (pair (Z x) (Z y)) (H.readGraph L) := by rw [← inf_assoc,inf_eq_left.2 hc]
      _ = c' ⊓ mem (pair z w) (H.readGraph L) := hM.symm

end EastonGround

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name

variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- The printed point that all larger cardinal indices stay cardinals
is checked in actual name semantics, not assumed on the equality of
ground index sizes. -/
theorem smallForcing_largeCardinalNoCollapse {t κ : Cardinal.{u}}
    (hω : ℵ₀ ≤ t) (hSize : #P ≤ t) (htκ : t < κ) :
    (cardinalCollapseTruth κ : B) = ⊥ := by
  let A : N := check (ordPreset κ.ord)
  let R (J : N) := ⨆ G : N,
    SetFormula.bankFunctionTruth A J G ⊓ SetFormula.bankCoverageTruth A J G
  have hR : ∀ x y : N, beq x y ⊓ R x ≤ R y :=
    EastonBV.predicate_iSup_any' (fun G => predicate_inf (functionalGraph_domain_congr A G)
      (coversGraph_domain_congr A G))
  change allNameSome A R = ⊥
  rw [allNameSome_checkOrdinal κ.ord R hR]
  apply bot_unique
  apply iSup_le
  intro i
  let d := i.toOrd.val
  let ψ := succ (max t #d.ToType)
  have hdκ : #d.ToType < κ := by rw [mk_toType]; exact lt_ord.1 i.toOrd.property
  have hψκ : ψ ≤ κ := succ_le_of_lt (max_lt_iff.2 ⟨htκ,hdκ⟩)
  have hψ : ψ.IsRegular := isRegular_succ (hω.trans (le_max_left _ _))
  have hdψ : #d.ToType < ψ := (le_max_right _ _).trans_lt (lt_succ _)
  have hPψ : #P < ψ := (hSize.trans (le_max_left _ _)).trans_lt (lt_succ _)
  have hPr := Protects.of_cc hψ hdψ (SparseNames.cc_of_card_lt hPψ)
  have hOrd : ψ.ord ≤ κ.ord := Cardinal.ord_le_ord.2 hψκ
  change (⨆ G : N, SetFormula.bankFunctionTruth A (check (ordPreset d)) G ⊓
    SetFormula.bankCoverageTruth A (check (ordPreset d)) G) ≤ ⊥
  apply iSup_le
  intro G
  have hf := bankFunctionTruth_mono_codomain (J := (check (ordPreset d) : N)) (G := G)
    (checkedOrdinal_sub_of_le hOrd)
  let _ : NoMaxOrder ψ.ord.ToType := Cardinal.noMaxOrder hψ.aleph0_le
  have hCov := coverage_forces_cofinalCheckedOrdinal (d := d) hOrd G
  refine (inf_le_inf hf hCov).trans ?_
  exact (hPr.actualCofinalGraph le_rfl (Classical.choice (stage_nonempty_of_regular hψ)) G).le

/-- Native preservation dossier for the original ordinary graph
number. The explicit typography of the assertion retains the
hypothesis at t and treats one separately from the large ordinal
values that are protected by the small order's chain condition. -/
theorem smallForcing_preserves_printed_ordinaryHostNumber {t ε : Cardinal.{u}}
    (hω : ℵ₀ ≤ t) (hε : ε ≤ t) (hP : #P = ε) (hPow : t ^ ε = t)
    (hPreservesT : (cardinalCollapseTruth t : B) = ⊥) :
    let u₀ := groundHostNumber t.ord.ToType
    (∀ p : P, namedLocalHostNumber (ordLabel t.ord) p = u₀) ∧
    (u₀ ≤ t → u₀ = 1) ∧
    (t < u₀ → (cardinalCollapseTruth u₀ : B) = ⊥) ∧
    (cardinalCollapseTruth t : B) = ⊥ := by
  have hV : #t.ord.ToType = t := mk_ord_toType t
  exact ⟨fun p => smallForcing_exact_local_hostNumber hω hε hP hPow p,
    fun h => groundHostNumber_eq_one_of_le (hω.trans_eq hV.symm) (h.trans_eq hV.symm),
    fun h => smallForcing_largeCardinalNoCollapse hω (hP.trans_le hε) h,
    hPreservesT⟩

end EastonGround

namespace EastonGround
open Set Order Cardinal Ordinal EastonBV EastonBV.Name
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- A one-element checked domain does not admit the only smaller
ordinal (zero) as an onto named graph. -/
theorem cardinalCollapseTruth_one : (cardinalCollapseTruth 1 : B) = ⊥ := by
  let A : N := check (ordPreset (1 : Cardinal.{u}).ord)
  let R (J : N) := ⨆ G : N,
    SetFormula.bankFunctionTruth A J G ⊓ SetFormula.bankCoverageTruth A J G
  have hR : ∀ x y : N, beq x y ⊓ R x ≤ R y :=
    EastonBV.predicate_iSup_any' (fun G => predicate_inf (functionalGraph_domain_congr A G)
      (coversGraph_domain_congr A G))
  change allNameSome A R = ⊥
  rw [allNameSome_checkOrdinal (1 : Cardinal.{u}).ord R hR]
  apply bot_unique
  apply iSup_le
  intro d
  let δ := d.toOrd.val
  have hd : δ = 0 :=
    lt_one_iff.1 ((show δ < (1 : Cardinal.{u}).ord from d.toOrd.property).trans_eq Cardinal.ord_one)
  have h₀ : 0 < (1 : Cardinal.{u}).ord := by rw [Cardinal.ord_one]; exact zero_lt_one
  let v : (1 : Cardinal.{u}).ord.ToType := Ordinal.ToType.mk ⟨0,h₀⟩
  let vv : N := check (ordLabel (1 : Cardinal.{u}).ord v)
  change (⨆ G : N,
    SetFormula.bankFunctionTruth A (check (ordPreset δ)) G ⊓
      SetFormula.bankCoverageTruth A (check (ordPreset δ)) G) ≤ ⊥
  rw [hd]
  apply iSup_le
  intro G
  apply le_trans inf_le_right
  have h := iInf_le (fun z : N => mem z A ⇨
    ⨆ i : N, mem i (check (ordPreset 0)) ⊓ mem (pair i z) G) vv
  rw [show mem vv A = ⊤ from checkedRoster_mem_at _ v,top_himp] at h
  change _ ≤ allNameSome (check (ordPreset 0)) (fun i => mem (pair i vv) G) at h
  rw [allNameSome_checkOrdinal _ _ (predicate_graph G vv)] at h
  exact h.trans (iSup_le (fun i => isEmptyElim i))

theorem smallForcing_oldHostNumber_is_preserved {t ε : Cardinal.{u}}
    (hω : ℵ₀ ≤ t) (hε : ε ≤ t) (hP : #P = ε) (hPow : t ^ ε = t)
    (hPreservesT : (cardinalCollapseTruth t : B) = ⊥) :
    let u₀ := groundHostNumber t.ord.ToType
    (∀ p : P, namedLocalHostNumber (ordLabel t.ord) p = u₀) ∧
      (cardinalCollapseTruth u₀ : B) = ⊥ := by
  obtain ⟨hEq,hSmall,hLarge,_⟩ := smallForcing_preserves_printed_ordinaryHostNumber
    (P := P) hω hε hP hPow hPreservesT
  refine ⟨hEq,?_⟩
  rcases le_or_gt (groundHostNumber t.ord.ToType) t with h | h
  · rw [hSmall h]
    exact cardinalCollapseTruth_one
  · exact hLarge h

end EastonGround

end

#print axioms EastonGround.groundScale_regularSource_protects
#print axioms EastonGround.Protects.singularDomain
#print axioms EastonGround.groundScale_noActualCofinalGraph_of_middle
#print axioms EastonBV.Name.mapWeights_mem
#print axioms EastonGround.capture_all_named_traces_short
#print axioms EastonGround.smallForcing_actualTupleRead
#print axioms EastonGround.smallForcing_commonCondition_descent
#print axioms EastonGround.ordinalDecision_card_le_of_small
#print axioms EastonGround.family_namedCover_below_iff
#print axioms EastonGround.belowBooleanCover_actualNamedGraph
#print axioms EastonGround.fixedGroundCover_ascent
#print axioms EastonGround.fixedBooleanCover_descent_below
#print axioms EastonGround.smallForcing_fixedCover_below_iff
#print axioms EastonGround.smallForcing_exact_local_hostNumber
#print axioms EastonGround.assignment_to_localActualEmbedding
#print axioms EastonGround.localActualEmbedding_to_assignment
#print axioms EastonGround.groundHostNumber_eq_one_of_le
#print axioms EastonGround.smallForcing_largeCardinalNoCollapse
#print axioms EastonGround.smallForcing_preserves_printed_ordinaryHostNumber
#print axioms EastonGround.cardinalCollapseTruth_one
#print axioms EastonGround.smallForcing_oldHostNumber_is_preserved
