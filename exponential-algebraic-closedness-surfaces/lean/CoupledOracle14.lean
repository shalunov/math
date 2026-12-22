module
public import InteractingProjection14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open Pair14 EAC.ResultI.Count.HP.Uniform.SurfaceSigns
variable {S I J H:Type} [Fintype I] [Fintype J] [Fintype H]
theorem pull_boundary {A B:Type} {P:A×ℝ→Prop} (h:BoundaryFinite P) (f:B→A) :
    BoundaryFinite (fun z:B×ℝ=>P (f z.1,z.2)) := by obtain ⟨K,H⟩:=h;exact ⟨K,fun x=>H (f x)⟩
theorem guard_boundary {P:S×ℝ→Prop} (hp:BoundaryFinite P) (G:S→Prop) :
    BoundaryFinite (fun z:S×ℝ=>G z.1 ∧ P z) := by
  obtain ⟨K,h⟩:=hp;refine ⟨K,fun x=>?_⟩;obtain ⟨T,hT,reg⟩:=h x
  exact ⟨T,hT,fun t ht=>(reg t ht).mono fun y hy=>and_congr_right (fun _=>hy)⟩
theorem varied_query (e:J→Bool) (a b:J→ParamPoly I 2) (q:S→I→ℝ) (Q:S→(J→Fin 3)→Prop) :
    BoundaryFinite (fun z:S×ℝ=>∃t:ℝ,Q z.1 (Signs (planar e a b (q z.1)) (z.2,t))) := by
  classical
  let P (s:J→Fin 3) (z:S×ℝ):=Q z.1 s ∧ ∃t:ℝ,Signs (planar e a b (q z.1)) (z.2,t)=s
  have H (s:J→Fin 3) : BoundaryFinite (P s) := guard_boundary (pull_boundary (fixed_sign e a b s) q) (fun x=>Q x s)
  have K:=finite_boolean_boundaries H (fun f=>∃s,f s)
  have eq (z:S×ℝ) : (∃s,P s z) ↔ ∃t:ℝ,Q z.1 (Signs (planar e a b (q z.1)) (z.2,t)) := by
    constructor
    · rintro ⟨s,hs,t,ht⟩;exact ⟨t,ht.symm ▸ hs⟩
    rintro ⟨t,ht⟩;exact ⟨_,ht,t,rfl⟩
  simpa only [eq] using K
def bankLift {L:Type} (p:ParamPoly I 2) : ParamPoly (I⊕L) 2 := MvPolynomial.map (rename Sum.inl).toRingHom p
theorem bankLift_at {L:Type} (p:ParamPoly I 2) (q:I→ℝ) (r:L→ℝ) :
    specialise (Sum.elim q r) (bankLift p)=specialise q p := by
  unfold specialise bankLift;rw [MvPolynomial.map_map];congr 1;ext s <;> simp
def cutEval (d:Fin 4→ℝ) (l u:Fin 3) :=
  (d 0<0 ∨ (d 0=0 ∧ l≠0) ∨ (0<d 0 ∧ l=2)) ∧
  (d 2<0 ∨ (d 2=0 ∧ u≠2) ∨ (0<d 2 ∧ u=0))
theorem cutEval_eq (d:Fin 4→ℝ) (v:ℝ) : cutEval d (sgn3 (v-d 1)) (sgn3 (v-d 3)) ↔ bandCode d v := by
  unfold cutEval bandCode sgn3;split_ifs <;> norm_num <;> grind
abbrev Marks (k:H→ℕ) := Σi:H,Fin (k i)×Bool
def sharpen (e:J→Bool) (f:H→Bool) (a b:J→ParamPoly I 2) (c g:H→ParamPoly I 2) (k:H→ℕ) :
    (J⊕Marks k→Bool) × (J⊕Marks k→ParamPoly (I⊕Marks k) 2) × (J⊕Marks k→ParamPoly (I⊕Marks k) 2) :=
  (Sum.elim e (fun w=>f w.1),Sum.elim (fun j=>bankLift (a j)) (fun w=>bankLift (c w.1)),
   Sum.elim (fun j=>bankLift (b j)) (fun w=>bankLift (g w.1)-C (X (.inr w))))
def cutValues (k:H→ℕ) (d:(i:H)→Fin (k i)×Fin 4→ℝ) (w:Marks k) := d w.1 (w.2.1,if w.2.2 then 3 else 1)
theorem sharpen_old (e:J→Bool) (f:H→Bool) (a b:J→ParamPoly I 2) (c g:H→ParamPoly I 2) (k:H→ℕ)
    (q:I→ℝ) (r:Marks k→ℝ) (j:J) (z:ℝ×ℝ) :
    let bank:=sharpen e f a b c g k
    planar bank.1 bank.2.1 bank.2.2 (Sum.elim q r) (.inl j) z=planar e a b q j z := by
  simp only [sharpen,planar,Pair14.val,Sum.elim_inl,readPoly,bankLift_at]
theorem sharpen_new (e:J→Bool) (f:H→Bool) (a b:J→ParamPoly I 2) (c g:H→ParamPoly I 2) (k:H→ℕ)
    (q:I→ℝ) (r:Marks k→ℝ) (w:Marks k) (z:ℝ×ℝ) :
    let bank:=sharpen e f a b c g k
    planar bank.1 bank.2.1 bank.2.2 (Sum.elim q r) (.inr w) z=planar f c g q w.1 z-r w := by
  simp only [sharpen,planar,Pair14.val,Sum.elim_inr,readPoly,map_sub,bankLift_at]
  simp [specialise];ring
/-- Atomic child calls can receive different coupled residuals. The previous
query communicates with its enclosing query only through its scalar input. -/
theorem coupled_oracle {R:H→S×ℝ→Prop} (hr:∀i,BoundaryFinite (R i)) (q:S→I→ℝ)
    (e:J→Bool) (a b:J→ParamPoly I 2) (f:H→Bool) (c g:H→ParamPoly I 2)
    (Q:S→(J→Fin 3)→(H→Prop)→Prop) :
    BoundaryFinite (fun z:S×ℝ=>∃t:ℝ,Q z.1 (Signs (planar e a b (q z.1)) (z.2,t))
      (fun i=>R i (z.1,planar f c g (q z.1) i (z.2,t)))) := by
  classical
  choose k d hd using fun j=>boundary_code (hr j)
  let T:=sharpen e f a b c g k
  let r (s:S):=cutValues k (fun i=>d i s)
  let read (s:S) (sig:J⊕Marks k→Fin 3) (i:H) := ∃l,cutEval (fun m=>d i s (l,m))
    (sig (.inr ⟨i,l,false⟩)) (sig (.inr ⟨i,l,true⟩))
  let P (s:S) (sig:J⊕Marks k→Fin 3):=Q s (sig ∘ Sum.inl) (read s sig)
  let par (s:S):=Sum.elim (q s) (r s)
  have F:=varied_query T.1 T.2.1 T.2.2 par P
  have first (s:S) (z:ℝ×ℝ) : Signs (planar T.1 T.2.1 T.2.2 (par s)) z ∘ Sum.inl=Signs (planar e a b (q s)) z := by
    funext j;exact congrArg sgn3 (sharpen_old e f a b c g k (q s) (r s) j z)
  have rest (s:S) (z:ℝ×ℝ) : read s (Signs (planar T.1 T.2.1 T.2.2 (par s)) z)=fun i=>R i (s,planar f c g (q s) i z) := by
    funext i;apply propext;rw [hd];apply exists_congr;intro l
    change cutEval _ (sgn3 (planar T.1 T.2.1 T.2.2 (par s) (.inr ⟨i,l,false⟩) z))
      (sgn3 (planar T.1 T.2.1 T.2.2 (par s) (.inr ⟨i,l,true⟩) z)) ↔ _
    rw [sharpen_new e f a b c g k (q s) (r s) ⟨i,l,false⟩,sharpen_new e f a b c g k (q s) (r s) ⟨i,l,true⟩]
    exact cutEval_eq _ _
  simpa only [P,first,rest] using F
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
