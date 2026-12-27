import DyadicRefine
import DyadicBudget

/-! Binary and countable open-cover bounds on the original fair array space. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {I k A B f : V}

/-- The common refinement certifies every extension of each inside cell.
No assignment to a particular open at the original window is required. -/
theorem costCover_union (sub : M.Sub I M.N) (_hk : M.E k M.N)
    (a : M.CostCover I (h.space I h.tape) (M.succ k) A)
    (b : M.CostCover I (h.space I h.tape) (M.succ k) B) :
    ∃ O, M.CostCover I (h.space I h.tape) k O ∧
      ∀ z, M.E z O ↔ M.E z A ∨ M.E z B := by
  obtain ⟨W,codes,opens⟩ := h.dyadic_two_opens a.1 b.1
  obtain ⟨O,opn,un⟩ := h.dyadic_open_union opens
  refine ⟨O,⟨opn,h.cheap_iff.mpr ?_⟩,?_⟩
  · intro n hn K hk C hc
    obtain ⟨m,L,F,hm,s,hl,bank,ext⟩ := h.dyadic_refine sub opens un hn hk hc
    exact h.dyadic_pullback (h.df_cells hn hk) (h.df_cells hm hl) s
      (fun x hx => ((hc x).mp hx).1) ext (h.dyadic_binary_bank hm hl codes a.2 b.2 bank)
  · intro z
    rw [un]
    constructor
    · rintro ⟨i,U,hi,iu,zu⟩
      rcases (codes _ _ hi).mp iu with rfl|rfl
      · exact .inl zu
      · exact .inr zu
    · rintro (za|zb)
      · exact ⟨_,A,h.ind.1,(codes _ _ h.ind.1).mpr (.inl rfl),za⟩
      · exact ⟨_,B,h.ind.1,(codes _ _ h.ind.1).mpr (.inr rfl),zb⟩

/-- The index and the geometric budget are both internal. The given graph
has values in the full internal powerset of the array space. -/
theorem costCover_countable_union (sub : M.Sub I M.N) (hk : M.E k M.N)
    (ff : M.IsFun f M.N (M.pow (h.space I h.tape)))
    (cost : ∀ n U p, M.E n M.N → M.App f n U → M.AddTrace k n p →
      M.CostCover I (h.space I h.tape) (M.succ p) U) :
    ∃ O, M.CostCover I (h.space I h.tape) k O ∧
      ∀ z, M.E z O ↔ ∃ n U, M.E n M.N ∧ M.App f n U ∧ M.E z U := by
  have opens : ∀ n U, M.E n M.N → M.App f n U → M.SquareOpen I (h.space I h.tape) U := by
    intro n U hn nu
    obtain ⟨p,_,e,_⟩ := h.add_total hk hn
    exact (cost n U p hn nu e).1
  obtain ⟨O,opn,un⟩ := h.dyadic_open_union opens
  refine ⟨O,⟨opn,h.cheap_iff.mpr ?_⟩,un⟩
  intro n hn K hnK C hc
  obtain ⟨m,L,F,hm,s,hl,bank,ext⟩ := h.dyadic_refine sub opens un hn hnK hc
  exact h.dyadic_pullback (h.df_cells hn hnK) (h.df_cells hm hl) s
    (fun x hx => ((hc x).mp hx).1) ext (h.dyadic_geometric_bank hm hl hk ff cost bank)

end IU872.ZF.Ops.Model
