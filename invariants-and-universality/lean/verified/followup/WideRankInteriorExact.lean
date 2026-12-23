module
public import WideRankCofinalityExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal Order
noncomputable section

theorem next_lt_of_small_cof {τ b : Cardinal.{0}} (hτ : τ.ord.cof < τ)
    (hb : b < τ) (hb0 : ℵ₀ ≤ b) : Order.succ b < τ := by
  apply (Order.succ_le_of_lt hb).lt_of_ne
  intro e
  rw [← e,(Cardinal.isRegular_succ hb0).cof_ord] at hτ
  exact (lt_irrefl _ hτ)

theorem padding_family {I J V : Type} (h : Cardinal.mk I ≤ Cardinal.mk J)
    (d : I → V) (v₀ : V) : ∃ f : J → V, ∀ i, ∃ j, f j=d i := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let f (j : J) := if h : ∃ i, e i=j then d h.choose else v₀
  refine ⟨f,fun i => ⟨e i,?_⟩⟩
  let hh : ∃ k, e k=e i := ⟨i,rfl⟩
  change (if h : ∃ k, e k=e i then d h.choose else v₀) = d i
  rw [dite_eq_left hh,e.injective hh.choose_spec]

theorem equal_cof_interior {δ τ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (hτ : Order.succ δ < τ) (hc : τ.ord.cof = Order.succ δ)
    (X : Type) (hX : τ < Cardinal.mk X) (hQ : SmallPresentation δ X)
    (S : Set (Initial τ × Initial τ)) :
    RectGenerated δ (Initial τ) (Initial τ) S := by
  let ρ := Order.succ τ
  let Y := Initial τ
  have hτ₀ : ℵ₀ ≤ τ := ((hδ.trans (Order.le_succ δ)).trans hτ.le)
  have hρ : Cardinal.IsRegular ρ := Cardinal.isRegular_succ hτ₀
  have hρX : ρ ≤ Cardinal.mk X := Order.succ_le_of_lt hX
  have hδρ : Order.succ δ < ρ := hτ.trans (Order.lt_succ τ)
  have hcτ : τ.ord.cof < τ := hc.trans_lt hτ
  let : NoMaxOrder Y := Cardinal.noMaxOrder hτ₀
  let : Nonempty Y := nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans_le hτ₀))
  obtain ⟨emb⟩ := (Cardinal.le_def Y X).mp ((Cardinal.mk_ord_toType τ).trans_le hX.le)
  obtain ⟨Q,hQco,hQcard⟩ := Order.exists_cof_eq (α:=Y)
  have hQ' : Cardinal.mk Q = Order.succ δ := hQcard.trans ((Ordinal.cof_toType τ.ord).trans hc)
  let base (i : Q) := max ℵ₀ (Cardinal.mk (Set.Iio i.val))
  let θ (i : Q) := Order.succ (base i)
  have hθr (i : Q) : Cardinal.IsRegular (θ i) := Cardinal.isRegular_succ (le_max_left _ _)
  have hθτ (i : Q) : θ i < τ := next_lt_of_small_cof hcτ
    (max_lt ((hδ.trans (Order.le_succ δ)).trans_lt hτ) (initial_segment_lt i.val)) (le_max_left _ _)
  have hθρ (i : Q) : Order.succ (θ i)<ρ := (Order.succ_le_of_lt (hθτ i)).trans_lt (Order.lt_succ τ)
  have hpad (i : Q) : ∃ f : Initial (θ i) → Y, ∀ j : Set.Iio i.val, ∃ k, f k=j.val :=
    padding_family ((le_max_right _ _).trans ((Order.le_succ (base i)).trans_eq
      (Cardinal.mk_ord_toType (θ i)).symm)) Subtype.val (Classical.choice ‹Nonempty Y›)
  choose L hL using hpad
  have covers (x : Y) : ∃ (i : Q) (k : Initial (θ i)), L i k=x := by
    obtain ⟨y,hy⟩ := exists_gt x
    obtain ⟨i,hi,hy'⟩ := hQco y
    obtain ⟨k,hk⟩ := hL ⟨i,hi⟩ ⟨x,hy.trans_le hy'⟩
    exact ⟨⟨i,hi⟩,k,hk⟩
  let A (i : Q) (k : Initial (θ i)) : Set X := emb '' sectionAt S (L i k)
  obtain ⟨a,ha,D,hD,hA⟩ := simultaneous_rank_packing X Q δ ρ hδ hρ hδρ hρX
    (hQ'.trans_le (hτ.trans hX).le) hQ θ hθr hθρ A
  let F : Set (Set X) := ⋃ i, D i
  have hF : Cardinal.mk F ≤ Order.succ δ :=
    small_union_card (hδ.trans (Order.le_succ δ)) hQ'.le D (fun i => (hD i).trans (Order.le_succ δ))
  let θ' := Order.succ (Order.succ δ)
  have hθr' : Cardinal.IsRegular θ' := Cardinal.isRegular_succ (hδ.trans (Order.le_succ δ))
  have hθ' : θ' < τ := next_lt_of_small_cof hcτ hτ (hδ.trans (Order.le_succ δ))
  have hθρ' : Order.succ θ'<ρ := (Order.succ_le_of_lt hθ').trans_lt (Order.lt_succ τ)
  obtain ⟨P,hP⟩ := padding_family (hF.trans ((Order.le_succ (Order.succ δ)).trans_eq
    (Cardinal.mk_ord_toType θ').symm)) (fun x : F => x.val) (∅ : Set X)
  have hunit : Cardinal.mk Unit ≤ Cardinal.mk X :=
    (Cardinal.mk_unit.trans_le Cardinal.one_le_aleph0).trans (hτ₀.trans hX.le)
  obtain ⟨b,hb,D',hD',hB⟩ := simultaneous_rank_packing X Unit δ ρ hδ hρ hδρ hρX hunit
    hQ (fun _ => θ') (fun _ => hθr') (fun _ => hθρ') (fun _ => P)
  let E : Set (Set Y) := (fun U => emb ⁻¹' U) '' D' ()
  have he : Cardinal.mk E ≤ δ := Cardinal.mk_image_le.trans (hD' ())
  have hf (x : Y) : ∃ r ≤ b+a, RankedSet δ E r (sectionAt S x) := by
    obtain ⟨i,k,hik⟩ := covers x
    obtain ⟨s,hs,hSs⟩ := hA i k
    have he' (d : Set X) (h : d∈D i) : ∃ r ≤ b, RankedSet δ (D' ()) r d := by
      obtain ⟨j,hj⟩ := hP ⟨d,Set.mem_iUnion.mpr ⟨i,h⟩⟩
      have hh := hB () j
      change ∃ r ≤ b, RankedSet δ (D' ()) r (P j) at hh
      have hj' : P j=d := hj
      rwa [hj'] at hh
    obtain ⟨r,hr,hSr⟩ := hSs.substitute b he'
    have hRow := hSr.preimage emb
    change RankedSet δ E r (emb ⁻¹' (emb '' sectionAt S (L i k))) at hRow
    rw [Set.preimage_image_eq _ emb.injective,hik] at hRow
    exact ⟨r,hr.trans (add_le_add_right hs b),hRow⟩
  have H := bounded_rows_generate hδ E he (b+a) (below_succ_add hδ hb ha) Set.univ (sectionAt S)
    (fun x _ => hf x)
  have e : rowsOn Set.univ (sectionAt S)=S := by ext z; simp [rowsOn,sectionAt]
  exact e ▸ H

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.equal_cof_interior
