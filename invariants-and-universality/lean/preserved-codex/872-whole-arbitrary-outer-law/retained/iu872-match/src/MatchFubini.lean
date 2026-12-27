import MatchBadOpen
import MatchSection

/-! The section theorem for the original dyadic null ideal. A single
incidence code records all precisions of the section test. -/
namespace IU872.ZF
universe u
variable {V : Type u}
namespace Ops
variable (M : Ops V)

def SectionAt (K Y Z B x l : V) :=
  ∃ P, M.CostCover K Y l P ∧ ∀ y, M.E y Y →
    (∀ w, M.E w Z → M.Sub x w → M.Sub y w → M.E w B) ∨ M.E y P

theorem section_at_fo (K Y Z B : V) :
    M.FO (fun t : V × V => M.SectionAt K Y Z B t.1 t.2) := by
  unfold SectionAt
  apply FO.ex
  apply FO.and
  · exact FO.subst₂ (p := M.CostCover K Y) (M.cost_fo K Y) (.prev .last) .last
  · unfold Sub
    zf_form

namespace Model
variable {M} (h : M.Model) {I J K k l p O : V}

/-- A price at k+l gives an exceptional set at k and section covers at l
off that set. This assertion does not require determinacy. -/
theorem cost_sections (sj : M.Sub J M.N) (sub : M.Sub I J) (diff : M.Diff J I K)
    (hk : M.E k M.N) (hl : M.E l M.N) (sum : M.AddTrace k l p)
    (co : M.CostCover J (h.space J h.tape) p O) :
    ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ∀ x, M.E x (h.space I h.tape) → ¬ M.E x P →
      ∃ Q, M.CostCover K (h.space K h.tape) l Q ∧ ∀ y, M.E y (h.space K h.tape) →
        ∀ w, M.E w (h.space J h.tape) → M.Sub x w → M.Sub y w → M.E w O → M.E y Q := by
  obtain ⟨P,cp,bound⟩ := h.cost_bad_open sj sub diff hk hl sum co
  exact ⟨P,cp,fun x hx xo => h.good_section sj sub diff co.1 hx (bound x hx xo)⟩

end Model
end Ops

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {I J K : V}

/-- Full internal tests have almost everywhere full sections. Both blocks
can be countably infinite, and the conclusion also covers the empty split. -/
theorem ae_split (sj : z.ops.Sub J z.ops.N) (sub : z.ops.Sub I J)
    (diff : z.ops.Diff J I K) {p : z.ops.El (z.model.space J z.model.tape) → Prop}
    (cp : z.ops.Internal (z.model.space J z.model.tape) p)
    (full : z.ops.AE J (z.model.space J z.model.tape) p) :
    z.ops.AE I (z.model.space I z.model.tape) (fun x =>
      z.ops.AE K (z.model.space K z.model.tape) (fun y =>
        ∀ w : z.ops.El (z.model.space J z.model.tape), z.ops.Sub x.val w.val →
          z.ops.Sub y.val w.val → p w)) := by
  obtain ⟨B,rep⟩ := cp
  let X := z.model.space I z.model.tape
  let Y := z.model.space K z.model.tape
  let Z := z.model.space J z.model.tape
  let F := fun (x : z.ops.El X) (l : z.ops.El z.ops.N) =>
    z.ops.SectionAt K Y Z B x.val l.val
  have fam : z.ops.Family X z.ops.N F :=
    z.model.family_of_formula X z.ops.N (z.ops.SectionAt K Y Z B) (z.ops.section_at_fo K Y Z B)
      (fun _ _ => Iff.rfl)
  have part (l : z.ops.El z.ops.N) : z.ops.AE I X (fun x => F x l) := by
    intro k hk
    obtain ⟨u,hu,sum,_⟩ := z.model.add_total hk l.property
    obtain ⟨O,co,hit⟩ := full u hu
    obtain ⟨P,cp',outside⟩ := z.model.cost_sections sj sub diff hk l.property sum co
    refine ⟨P,cp',?_⟩
    intro x
    by_cases xp : R x.val P
    · exact .inr xp
    obtain ⟨Q,cq,cover⟩ := outside _ x.property xp
    refine .inl ⟨Q,cq,?_⟩
    intro y hy
    by_cases yq : R y Q
    · exact .inr yq
    left
    intro w hw xw yw
    exact (rep.2 ⟨w,hw⟩).mpr ((hit ⟨w,hw⟩).resolve_right
      (fun wo => yq (cover y hy w hw xw yw wo)))
  have si : z.ops.Sub I z.ops.N := fun i hi => sj i (sub _ hi)
  intro k hk
  obtain ⟨P,cap,hp⟩ := z.dyadic_ae_family si fam part k hk
  refine ⟨P,cap,?_⟩
  intro x
  apply (hp x).imp_left
  intro good l hl
  obtain ⟨Q,cq,q⟩ := good ⟨l,hl⟩
  refine ⟨Q,cq,?_⟩
  intro y
  exact (q _ y.property).imp_left fun a w xw yw => (rep.2 w).mp (a _ w.property xw yw)

end ZFAD
end IU872.ZF
