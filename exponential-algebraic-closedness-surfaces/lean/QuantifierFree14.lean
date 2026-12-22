module
public import ScalarCompiler14
public import Mathlib.ModelTheory.Complexity
@[expose] public section
noncomputable section
open Set Function Polynomial FirstOrder FirstOrder.Language
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Program
variable {S β : Type} {n : ℕ}

def truth (P:Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 0 1

theorem writes_one : Writes (fun _ : β→ℝ=>(1:ℝ)) := by
  intro γ ρ p; simpa only [Int.cast_one] using (writes_num (β:=β) 1 ρ p)

set_option backward.isDefEq.respectTransparency false in
/-- A Boolean formula is lowered to an actual total real program, including
tests whose results are fed into subsequent transcendental calls. -/
theorem writes_qf {φ : base.BoundedFormula β n} (h : φ.IsQF) :
    ∃f:(β⊕Fin n→ℝ)→ℝ,Writes f ∧ ∀v,
      f v=truth (φ.Realize (v∘Sum.inl) (v∘Sum.inr)) := by
  classical
  induction h with
  | falsum=>exact ⟨fun _=>1,writes_one (β:=β⊕Fin n),fun _=>by simp [truth,BoundedFormula.Realize]⟩
  | of_isAtomic h=>
    cases h with
    | rel s ts=>exact s.elim
    | equal a b=>
      let f:=fun v:β⊕Fin n→ℝ=>a.realize v
      let g:=fun v:β⊕Fin n→ℝ=>b.realize v
      let d:=fun v:β⊕Fin n→ℝ=>if f v<g v then (1:ℝ) else 0
      let c:=fun v:β⊕Fin n→ℝ=>if g v<f v then (1:ℝ) else 0
      have w1:Writes d := writes_flag (f:=f) (g:=g) (writes_term a) (writes_term b)
      have w2:Writes c := writes_flag (f:=g) (g:=f) (writes_term b) (writes_term a)
      refine ⟨fun v=>d v+c v,writes_ring (f:=d) (g:=c) w1 w2 .add,?_⟩
      intro v
      have hv : Sum.elim (v∘Sum.inl) (v∘Sum.inr)=v := by funext j;cases j <;> rfl
      rw [BoundedFormula.realize_bdEqual,hv]
      change (if f v<g v then 1 else 0)+(if g v<f v then 1 else 0)=truth (f v=g v)
      rcases lt_trichotomy (f v) (g v) with l|e|r
      · simp [truth,l,l.ne,l.not_gt]
      · simp [truth,e]
      simp [truth,r,r.not_gt,ne_of_gt r]
  | imp _ _ ih ip=>
    obtain ⟨f,wf,hf⟩:=ih;obtain ⟨g,wg,hg⟩:=ip
    let e:=fun v:β⊕Fin n→ℝ=>1-f v
    have we:Writes e := writes_ring (f:=fun _=>1) (g:=f) (writes_one (β:=β⊕Fin n)) wf .sub
    refine ⟨fun v=>e v*g v,writes_ring (f:=e) (g:=g) we wg .mul,?_⟩
    intro v
    simp only [e,hf,hg,BoundedFormula.realize_imp]
    unfold truth;split_ifs <;> simp_all

def input (x:S) (t:ℝ) : Option (S→ℝ)→ℝ := Option.elim' t (fun a=>a x)

/-- Uniform empty-interior bound for *every* actual quantifier-free formula
of the exact real exp/arctan field used in the parent equivalence, with
total inversion and internal comparison flags. Constants may depend
arbitrarily on external parameters. -/
theorem quantifier_free {φ : base.BoundedFormula β n} (h : φ.IsQF)
    (u:β→Option (S→ℝ)) (b:Fin n→Option (S→ℝ)) : ∃K,∀x:S,
    interior {t | φ.Realize (input x t∘u) (input x t∘b)}=∅ →
      Size (fun t=>φ.Realize (input x t∘u) (input x t∘b)) K := by
  classical
  obtain ⟨f,wf,hf⟩:=writes_qf h
  let T:=OpenTower.ofGlobal (Tower.base S)
  let pack:=Option.elim' (X:Polynomial (S→ℝ)) (fun a=>C a)
  let w:=pack∘Sum.elim u b
  have eq (x:S) (t:ℝ) (a:Option (S→ℝ)) : T.ev x t (pack a)=input x t a := by
    cases a <;> simp [T,OpenTower.ofGlobal,Tower.base,pack,input,ScalarCode.coeffMap]
  obtain ⟨K,hK⟩:=writes_uniform wf T w
  refine ⟨K,fun x thin=>?_⟩
  have H (t:ℝ) : (t∈T.dom x ∧ f (fun j=>T.ev x t (w j))=0) ↔ φ.Realize (input x t∘u) (input x t∘b) := by
    rw [hf];change (t∈(univ:Set ℝ) ∧ _) ↔ _
    simp only [mem_univ,true_and,truth,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
    have h1 : (fun j=>T.ev x t (w j))∘Sum.inl=input x t∘u := funext fun _=>eq _ _ _
    have h2 : (fun j=>T.ev x t (w j))∘Sum.inr=input x t∘b := funext fun _=>eq _ _ _
    rw [h1,h2]
  simpa only [H] using hK x (by simpa only [H] using thin)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Program
end
