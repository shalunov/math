module
public import ProgramGerm14
public import QuantifierFree14
public import AlgebraicProjection14
@[expose] public section
noncomputable section
open Set Filter Topology Function Polynomial FirstOrder FirstOrder.Language
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Program
variable {β S : Type}

theorem written_germ {f:(β→ℝ)→ℝ} (wf:Writes f) (v:β→Option (S→ℝ)) :
    ∃K,∀x:S,∃E:Finset ℝ,E.card≤K ∧ ∀t∉E,Germ (fun y=>f (input x y∘v)) t := by
  classical
  obtain ⟨p,hp⟩:=wf id (.read none)
  let T:=OpenTower.ofGlobal (Tower.base S)
  let w:β→Polynomial (S→ℝ):=Option.elim' X (fun a=>C a) ∘v
  have eq (x:S) (t:ℝ) : (fun j=>T.ev x t (w j))=input x t∘v := by
    funext j;cases h:v j <;> simp [T,w,OpenTower.ofGlobal,Tower.base,input,h,ScalarCode.coeffMap,Function.comp_def]
  have e (x:S) : (fun t=>p.run (fun j=>T.ev x t (w j)))=(fun y=>f (input x y∘v)) := by
    funext t;rw [eq,hp];rfl
  obtain ⟨K,H⟩:=p.regular T w
  refine ⟨K,fun x=>?_⟩
  have small : Size (fun t=>¬Germ (fun y=>f (input x y∘v)) t) K := by
    intro s hs;apply H x s;intro t ht;refine ⟨mem_univ _,?_⟩
    change ¬Germ (fun y=>p.run (fun j=>T.ev x y (w j))) t
    rw [e];exact hs t ht
  let E:=(OpenTower.finite_cut small).toFinset
  exact ⟨E,small E (by simp [E]),fun t ht=>by simpa [E] using ht⟩

theorem term_germ (t:base.Term β) (v:β→Option (S→ℝ)) :
    ∃K,∀x:S,∃E:Finset ℝ,E.card≤K ∧ ∀u∉E,Germ (fun y=>t.realize (input x y∘v)) u :=
  written_germ (f:=fun w=>t.realize w) (writes_term t) v

theorem qf_boundary {n:ℕ} {φ : base.BoundedFormula β n} (h:φ.IsQF)
    (u:β→Option (S→ℝ)) (b:Fin n→Option (S→ℝ)) :
    BoundaryFinite (fun z:S×ℝ=>φ.Realize (input z.1 z.2∘u) (input z.1 z.2∘b)) := by
  obtain ⟨f,wf,hf⟩:=writes_qf h
  obtain ⟨K,H⟩:=written_germ wf (Sum.elim u b)
  refine ⟨K,fun x=>?_⟩
  obtain ⟨E,hE,good⟩:=H x
  refine ⟨E,hE,fun t ht=>?_⟩
  have eq (s:ℝ) : f (input x s∘Sum.elim u b)=0 ↔ φ.Realize (input x s∘u) (input x s∘b) := by
    rw [hf];simp only [truth,ite_eq_left_iff,one_ne_zero,imp_false,not_not];rfl
  filter_upwards [(good t ht).2] with y hy
  exact (eq y).symm.trans (hy.trans (eq t))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Program
end
