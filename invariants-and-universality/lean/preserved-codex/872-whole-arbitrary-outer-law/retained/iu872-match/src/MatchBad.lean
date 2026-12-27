import MatchMarkov
import MatchSplit

/-! The finite Markov bound for sections of a square-open cover. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I J K O k l p n A B F : V}

theorem split_markov (sub : M.Sub I J) (diff : M.Diff J I K)
    (hk : M.E k M.N) (hl : M.E l M.N) (sum : M.AddTrace k l p)
    (co : M.CostCover J (h.space J h.tape) p O) (hn : M.E n M.N)
    (ca : M.Cells I n A) (cb : M.Cells K n B) (sf : M.Sub F (h.space A M.two))
    (bad : ∀ a C, M.E a F →
      (∀ b, M.E b C ↔ M.E b (h.space B M.two) ∧
        ∀ w, M.E w (h.space J h.tape) → M.Matches a w → M.Matches b w → M.E w O) →
      ¬ M.DPrice l C (h.space B M.two)) :
    M.DPrice k F (h.space A M.two) := by
  obtain ⟨W,cw⟩ := h.cells_exist J n
  have aw : M.Sub A W := by
    intro z hz
    obtain ⟨i,j,hi,ni,nj,e⟩ := (ca _).mp hz
    exact (cw _).mpr ⟨i,j,sub _ hi,ni,nj,e⟩
  have split : M.Diff W A B := by
    intro z
    constructor
    · intro hz
      obtain ⟨i,j,hi,ni,nj,rfl⟩ := (cb _).mp hz
      obtain ⟨ij,notI⟩ := (diff _).mp hi
      refine ⟨(cw _).mpr ⟨i,j,ij,ni,nj,rfl⟩,?_⟩
      intro a
      obtain ⟨i',j',hi',_,_,e⟩ := (ca _).mp a
      exact notI ((h.op_inj.mp e).1.symm ▸ hi')
    · rintro ⟨hz,na⟩
      obtain ⟨i,j,ij,ni,nj,rfl⟩ := (cw _).mp hz
      have ik := (diff i).mpr ⟨ij,fun hi => na ((ca _).mpr ⟨i,j,hi,ni,nj,rfl⟩)⟩
      exact (cb _).mpr ⟨i,j,ik,ni,nj,rfl⟩
  let P := fun a b => ∀ w, M.E w (h.space J h.tape) →
    M.Matches a w → M.Matches b w → M.E w O
  obtain ⟨R,typed,er⟩ := h.graph (h.space A M.two) (h.space B M.two) P
    (by unfold P Matches; zf_form)
  obtain ⟨D,inside⟩ := h.inside_exists (h.space W M.two) (h.space J h.tape) O
  have price : M.DPrice p D (h.space W M.two) :=
    h.dprice_iff.mpr (h.cheap_iff.mp co.2 _ hn _ cw _ inside)
  have cert (a b x) (ab : M.App R a b) (fx : M.IsFun x W M.two)
      (ax : M.Sub a x) (bx : M.Sub b x) : M.E x D := by
    refine (inside _).mpr ⟨h.space_iff.mpr fx,?_⟩
    intro w hw xw
    exact ((er _ _).mp ab).2.2 w hw (fun i j v e => xw i j v (ax _ e))
      (fun i j v e => xw i j v (bx _ e))
  have cap := h.split_price aw split typed cert price
  obtain ⟨y,fy,_⟩ := h.const_fun B h.zero_bit
  refine h.match_markov (h.df_space (h.df_cells hn ca)) (h.df_space (h.df_cells hn cb))
    hk hl sum sf typed cap ?_ ⟨y,h.space_iff.mpr fy⟩
  intro a ha C ec
  apply bad a C ha
  intro b
  exact (ec b).trans (and_congr_right fun hb =>
    (er _ _).trans ((and_iff_right (sf _ ha)).trans (and_iff_right hb)))

end IU872.ZF.Ops.Model
