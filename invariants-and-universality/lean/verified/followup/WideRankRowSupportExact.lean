module
public import WideRankBoundedRowsExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

theorem RankedSet.mono_generators {X : Type} {δ : Cardinal.{0}} {a : Ordinal.{0}}
    {D E : Set (Set X)} (he : D ⊆ E) {T : Set X} (h : RankedSet δ D a T) :
    RankedSet δ E a T := by
  induction h with
  | basic h => exact .basic (he h)
  | empty => exact .empty
  | compl _ ih => exact .compl ih
  | iUnion hI _ ih => exact .iUnion hI ih

theorem small_union_card {X I : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) (hI : Cardinal.mk I ≤ δ)
    (D : I → Set X) (hD : ∀ i, Cardinal.mk (D i) ≤ δ) :
    Cardinal.mk (⋃ i, D i) ≤ δ :=
  (Cardinal.mk_iUnion_le D).trans ((mul_le_mul' hI (ciSup_le' hD)).trans_eq (Cardinal.mul_eq_self hδ))

def sectionAt {X Y : Type} (S : Set (X×Y)) (x : X) : Set Y := {y | (x,y) ∈ S}

theorem rectangular_code_rows {X Y : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    {a : Ordinal.{0}} {R : Set (X×Y)} (h : RankedSet δ (RectFamily X Y) a R) :
    ∃ D : Set (Set Y), Cardinal.mk D ≤ δ ∧ ∀ x, RankedSet δ D a (sectionAt R x) := by
  induction h with
  | basic h =>
    obtain ⟨U,_,V,_,rfl⟩ := h
    have hc : Cardinal.mk ({V} : Set (Set Y)) ≤ δ := by
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_le_aleph0.trans hδ
    refine ⟨{V},hc,fun x => ?_⟩
    change RankedSet δ {V} 0 (sectionAt (U×ˢV) x)
    by_cases hx : x∈U
    · have hh : sectionAt (U×ˢV) x = V := by ext y; simp [sectionAt,Set.mem_prod,hx]
      rw [hh]
      exact .basic (by simp)
    · have hh : sectionAt (U×ˢV) x = ∅ := by ext y; simp [sectionAt,Set.mem_prod,hx]
      rw [hh]
      exact .empty
  | empty => exact ⟨∅,by simp,fun _ => .empty⟩
  | compl h ih =>
    obtain ⟨D,hD,h⟩ := ih
    exact ⟨D,hD,fun x => .compl (h x)⟩
  | @iUnion I _ T hI _ ih =>
    choose D hD hT using ih
    refine ⟨⋃ i, D i,small_union_card hδ hI D hD,fun x => ?_⟩
    have eq : sectionAt (⋃ i, T i) x = ⋃ i, sectionAt (T i) x := by
      ext y; simp [sectionAt]
    rw [eq]
    exact .iUnion hI (fun i => (hT i x).mono_generators (Set.subset_iUnion D i))

theorem rectangular_rows {X Y : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    {S : Set (X×Y)} (h : RectGenerated δ X Y S) :
    ∃ a < (Order.succ δ).ord, ∃ D : Set (Set Y), Cardinal.mk D ≤ δ ∧
      ∀ x, RankedSet δ D a (sectionAt S x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.lt_succ hδ,rectangular_code_rows hδ ha⟩

theorem RankedSet.substitute {X : Type} {δ : Cardinal.{0}} {D E : Set (Set X)}
    (β : Ordinal.{0}) (he : ∀ d ∈ D, ∃ r ≤ β, RankedSet δ E r d)
    {a : Ordinal.{0}} {s : Set X} (h : RankedSet δ D a s) :
    ∃ r ≤ β+a, RankedSet δ E r s := by
  induction h with
  | basic h => simpa only [add_zero] using he _ h
  | empty => exact ⟨0,bot_le,.empty⟩
  | @compl a _ _ ih =>
    obtain ⟨r,hr,hw⟩ := ih
    refine ⟨Order.succ r,?_ , .compl hw⟩
    have e : β+Order.succ a = Order.succ (β+a) := by simp only [Order.succ_eq_add_one,add_assoc]
    rw [e]
    exact Order.succ_le_succ hr
  | @iUnion I a s hI _ ih =>
    choose r hr hR using ih
    refine ⟨⨆ i, Order.succ (r i),Ordinal.iSup_le (fun i => ?_),.iUnion hI hR⟩
    have e : β+Order.succ (a i) = Order.succ (β+a i) := by simp only [Order.succ_eq_add_one,add_assoc]
    have hh : Order.succ (r i) ≤ β+Order.succ (a i) := by rw [e]; exact Order.succ_le_succ (hr i)
    exact hh.trans (add_le_add_right (Ordinal.le_iSup (fun i => Order.succ (a i)) i) β)

theorem below_succ_add {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) {a b : Ordinal.{0}}
    (ha : a<(Order.succ δ).ord) (hb : b<(Order.succ δ).ord) : a+b<(Order.succ δ).ord := by
  rw [← Cardinal.card_le_iff] at ha hb ⊢
  rw [Ordinal.card_add]
  exact (add_le_add ha hb).trans_eq (Cardinal.add_eq_self hδ)

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.rectangular_rows
#print axioms InvariantsUniversality.RankPacking.RankedSet.substitute
