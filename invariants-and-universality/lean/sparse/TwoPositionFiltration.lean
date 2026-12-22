module
public import ClosedVertexFiltration

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper.TwoPositionFiltration
open IU.Root
noncomputable section

variable {I V : Type u} [LinearOrder I] [Nonempty I] {G : SimpleGraph V} {κ : Cardinal.{u}}
  (E : GraphEnumeration G κ) (t : I → Cardinal.{u})

abbrev Shadow (i : I) := {j : I // j < i}

def sigma (i : I) : Cardinal.{u} := ⨆ j : Shadow i, t j.val

def layer (i : I) : Set V := filteredLevel E (t i)
def past (i : I) : Set V := {x | ∃ j < i, x ∈ layer E t j}

omit [Nonempty I] in
theorem level_le_sigma {i j : I} (h : j < i) : t j ≤ sigma t i :=
  le_ciSup (f := fun k : Shadow i => t k.val) Cardinal.bddAbove_of_small ⟨j,h⟩

omit [Nonempty I] in
theorem level_past_cut (i : I) : past E t i ⊆ filteredLevel E (sigma t i) := by
  rintro x ⟨j,hj,hx⟩
  exact filteredLevel_mono E (level_le_sigma t hj) hx

omit [Nonempty I] in
/-- The exact past is the continuous cutoff at the full cardinal supremum,
including the equality case at a genuine limit of earlier stages. -/
theorem past_eq_cut (hω : ∀ i, ℵ₀ ≤ t i) (i : I) (hPos : ∃ j, j < i) :
    past E t i = filteredLevel E (sigma t i) := by
  apply Set.Subset.antisymm (level_past_cut E t i)
  intro x hx
  by_cases hMax : ∃ j : Shadow i, t j.val = sigma t i
  · obtain ⟨j,hj⟩ := hMax
    refine ⟨j.val,j.property,?_⟩
    change x ∈ filteredLevel E (t j.val)
    rwa [hj]
  have hLt (j : Shadow i) : t j.val < sigma t i :=
    (level_le_sigma t j.property).lt_of_ne (fun h => hMax ⟨j,h⟩)
  obtain ⟨j,hj⟩ := hPos
  have hlim : Order.IsSuccLimit (sigma t i) := by
    rcases Order.isMin_or_mem_range_succ_or_isSuccLimit (sigma t i) with hMin | hsucc | hLim
    · exact (Cardinal.aleph0_pos.not_ge ((hω j).trans ((level_le_sigma t hj).trans_eq hMin.eq_bot))).elim
    · obtain ⟨d,hd⟩ := hsucc
      have he : sigma t i ≤ d := ciSup_le' (fun k : Shadow i => Order.le_of_lt_succ (hd.symm ▸ hLt k))
      exact ((Order.lt_succ d).not_ge (hd.le.trans he)).elim
    · exact hLim
  obtain ⟨s,_,hs,hsx⟩ := (filteredLevel_limit E hlim (hLt ⟨j,hj⟩) x).mp hx
  obtain ⟨k,hk⟩ := exists_lt_of_lt_ciSup' (f := fun k : Shadow i => t k.val) hs
  exact ⟨k.val,k.property,filteredLevel_mono E hk.le hsx⟩

omit [Nonempty I] in
theorem past_size (hω : ∀ i, ℵ₀ ≤ t i) (i : I) :
    Cardinal.mk (past E t i) ≤ sigma t i := by
  by_cases hPos : ∃ j, j < i
  · obtain ⟨j,hj⟩ := hPos
    rw [past_eq_cut E t hω i ⟨j,hj⟩]
    exact mk_filteredLevel_le E ((hω j).trans (level_le_sigma t hj))
  · let : IsEmpty (past E t i) := ⟨fun x => by
      obtain ⟨j,hji,_⟩ := x.property
      exact hPos ⟨j,hji⟩⟩
    exact (Cardinal.mk_eq_zero _).trans_le zero_le

structure Scaled where
  well : WellFounded ((· < ·) : I → I → Prop)
  κSing : κ.IsSingular
  hi : ∀ i, ℵ₀ ≤ t i
  below : ∀ i, t i < κ
  strict : StrictMono t
  cofinal : (⨆ i, t i) = κ

variable (S : Scaled (κ := κ) t)

include S in
theorem eventually_in_layer (x : V) : ({i : I | x ∈ layer E t i} : Set I).Nonempty := by
  let k : I := Classical.ofNonempty
  have hx : x ∈ filteredLevel E κ := by rw [filteredLevel_top]; exact Set.mem_univ _
  obtain ⟨r,_,hr,hrx⟩ := (filteredLevel_limit E S.κSing.isSuccLimit (S.below k) x).mp hx
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup' (f := t) (hr.trans_le S.cofinal.ge)
  exact ⟨i,filteredLevel_mono E hi.le hrx⟩

def entry (x : V) : I := S.well.min _ (eventually_in_layer E t S x)

theorem entry_mem (x : V) : x ∈ layer E t (entry E t S x) :=
  show entry E t S x ∈ {i : I | x ∈ layer E t i} from
    S.well.min_mem {i : I | x ∈ layer E t i} (eventually_in_layer E t S x)

theorem entry_le_iff (i : I) (x : V) : entry E t S x ≤ i ↔ x ∈ layer E t i :=
  ⟨fun h => filteredLevel_mono E (S.strict.monotone h) (entry_mem E t S x),
    fun h => le_of_not_gt (S.well.not_lt_min _ (show i ∈ {i | x ∈ layer E t i} from h))⟩

theorem older_iff (i : I) (x : V) : entry E t S x < i ↔ x ∈ past E t i := by
  constructor
  · intro h
    exact ⟨entry E t S x,h,entry_mem E t S x⟩
  · rintro ⟨j,hj,hx⟩
    exact ((entry_le_iff E t S j x).mpr hx).trans_lt hj

/-- A genuine old-to-new edge forces the strict >sigma guard, not just
≥sigma. The case where the old degree equals a limit cutoff is ruled out
by the exact finite-closure continuity lemma. -/
theorem forward_strict_sigma {x y : V} (hA : G.Adj x y)
    (he : entry E t S x < entry E t S y) :
    sigma t (entry E t S y) < valency G x := by
  let i := entry E t S y
  have hp : x ∈ past E t i := (older_iff E t S i x).mp he
  have hz : y ∉ past E t i := fun h => (lt_irrefl _ ((older_iff E t S i y).mpr h))
  apply lt_of_not_ge
  intro hr
  have hP := past_eq_cut E t S.hi i ⟨entry E t S x,he⟩
  have hX : x ∈ filteredLevel E (sigma t i) := hP ▸ hp
  have hY := filteredLevel_neighbor_closed E hX hr hA
  exact hz (hP.symm ▸ hY)

theorem finite_star_present_here_and_after {x y : V} (h : G.Adj x y) (hF : valency G x < ℵ₀)
    {i : I} (hi : entry E t S x ≤ i) : y ∈ layer E t i :=
  filteredLevel_neighbor_closed E ((entry_le_iff E t S i x).mp hi) (hF.le.trans (S.hi i)) h

omit [Nonempty I] in
include S in
theorem initial_table_size (i : I) : Cardinal.mk (layer E t i) ≤ t i := mk_filteredLevel_le E (S.hi i)

#print axioms past_eq_cut
#print axioms past_size
#print axioms forward_strict_sigma
#print axioms finite_star_present_here_and_after

end
end IU.ValencyUpper.TwoPositionFiltration
