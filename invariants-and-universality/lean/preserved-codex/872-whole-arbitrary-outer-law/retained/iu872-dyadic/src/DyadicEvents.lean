import DyadicPrice

/-! All unions below are sets in the structure. A relation can list two
opens at every index, or be an actual function graph on internal omega. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I R W O H n m k p F A B : V}
include h
set_option maxHeartbeats 3000000

theorem dyadic_open_union
    (opens : ∀ i U, M.E i M.N → M.App W i U → M.SquareOpen I R U) :
    ∃ O, M.SquareOpen I R O ∧
      ∀ z, M.E z O ↔ ∃ i U, M.E i M.N ∧ M.App W i U ∧ M.E z U := by
  let P := fun z => ∃ i U, M.E i M.N ∧ M.App W i U ∧ M.E z U
  obtain ⟨O,e⟩ := h.sep R P (by unfold P; zf_form)
  have eq (z) : M.E z O ↔ P z := by
    refine (e z).trans ⟨And.right,fun a => ⟨?_,a⟩⟩
    obtain ⟨i,U,hi,iu,zu⟩ := a
    exact (opens _ _ hi iu).1 z zu
  refine ⟨O,⟨fun z hz => ((e z).mp hz).1,?_⟩,eq⟩
  intro z hz
  obtain ⟨i,U,hi,iu,zu⟩ := (eq z).mp hz
  obtain ⟨l,K,x,hl,hK,fx,matchz,inside⟩ := (opens _ _ hi iu).2 z zu
  exact ⟨l,K,x,hl,hK,fx,matchz,fun w hw mw =>
    (eq w).mpr ⟨i,U,hi,iu,inside w hw mw⟩⟩

theorem dyadic_two_opens (a : M.SquareOpen I R A) (b : M.SquareOpen I R B) :
    ∃ W, (∀ i U, M.E i M.N → (M.App W i U ↔ U = A ∨ U = B)) ∧
      ∀ i U, M.E i M.N → M.App W i U → M.SquareOpen I R U := by
  obtain ⟨W,_,e⟩ := h.graph M.N (M.pow R) (fun _ U => U = A ∨ U = B) (by zf_form)
  have both (U) (u : U = A ∨ U = B) : M.SquareOpen I R U := by
    rcases u with rfl|rfl
    · exact a
    · exact b
  refine ⟨W,?_,fun i U _ eU => both _ ((e i U).mp eU).2.2⟩
  exact fun i U hi => (e i U).trans ⟨fun t => t.2.2,
    fun u => ⟨hi,h.pow.mpr (both _ u).1,u⟩⟩

/-- Reverse induction up to an internal endpoint. The implication is a
finite formula, so the ordinary archived internal induction suffices. -/
theorem dyadic_back (hm : M.E m M.N) (P : V → Prop) (fo : M.FO P)
    (last : P m) (step : ∀ i, M.E i m → P (M.succ i) → P i) : P M.zero := by
  obtain ⟨S,e⟩ := h.sep M.N P fo
  let Q := fun i => M.E i (M.succ m) → M.E i S → M.E M.zero S
  have next : ∀ i, M.E i M.N → Q i → Q (M.succ i) := by
    intro i hi ih sm si
    have im := h.ord_prev hm sm
    exact ih (h.succ.mpr (.inl im)) ((e i).mpr ⟨hi,step _ im ((e _).mp si).2⟩)
  exact ((e _).mp (h.nat_ind Q (by unfold Q; zf_form) (fun _ x => x) next hm
    h.ord_next ((e _).mpr ⟨hm,last⟩))).2

omit h in
/-- Suffix estimates use the original graph of addition, with no external
iteration over the initial segment m. -/
theorem dyadic_budget_syntax (k H R W m : V) :
    M.FO (fun n => ∀ p, M.AddTrace k n p → ∀ F, M.DBank H R W m n F → M.DPrice p F H) := by
  unfold AddTrace DBank Matches DPrice Bits Cross Injects IsFun
  zf_form

theorem dyadic_budget_end (bank : M.DBank H R W m m F) : M.DPrice p F H := by
  apply h.dprice_empty
  intro x hx
  obtain ⟨_,_,_,e,ne,_⟩ := (bank x).mp hx
  exact ne e

theorem dyadic_budget_split (fw : M.IsFun W M.N (M.pow R))
    (bank : M.DBank H R W m n F) (now : M.Inside H R O A) (app : M.App W n O)
    (rest : M.DBank H R W m (M.succ n) B) :
    ∀ x, M.E x F → M.E x A ∨ M.E x B := by
  intro x hx
  obtain ⟨xh,i,U,hi,ni,iu,c⟩ := (bank _).mp hx
  by_cases e : i = n
  · subst i
    obtain rfl := h.app_unique fw iu app
    exact .inl ((now _).mpr ⟨xh,c⟩)
  · exact .inr ((rest _).mpr ⟨xh,i,U,hi,fun a => (h.succ.mp a).elim ni e,iu,c⟩)

end IU872.ZF.Ops.Model
