module
public import CharbonnelClip14
public import ManySignCompile14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceSigns
variable {k:ℕ}
def err : {k:ℕ}→(Fin k→Fin 3)→(Fin k→ℝ)→ℝ
  | 0,_,_=>0
  | _+1,s,u=>max (if s 0=1 then |u 0| else 0) (err (Fin.tail s) (Fin.tail u))
def margin : {k:ℕ}→(Fin k→Fin 3)→(Fin k→ℝ)→ℝ
  | 0,_,_=>1
  | _+1,s,u=>min (if s 0=0 then -u 0 else if s 0=2 then u 0 else 1) (margin (Fin.tail s) (Fin.tail u))

theorem err_nonneg (s:Fin k→Fin 3) (u:Fin k→ℝ) : 0≤err s u := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact (ih _ _).trans (le_max_right ..)
theorem err_lt (s:Fin k→Fin 3) (u:Fin k→ℝ) (e:ℝ) : err s u<e ↔ 0<e ∧ ∀i,s i=1→|u i|<e := by
  induction k with
  | zero=>simp [err]
  | succ k ih=>by_cases h:s 0=1 <;> simp [err,h,max_lt_iff,ih,Fin.forall_fin_succ,Fin.tail]; tauto
theorem err_zero (s:Fin k→Fin 3) (u:Fin k→ℝ) : err s u=0 ↔ ∀i,s i=1→u i=0 := by
  induction k with
  | zero=>simp [err]
  | succ k ih=>
    rw [Fin.forall_fin_succ,err,le_antisymm_iff]
    have e:=err_nonneg (Fin.tail s) (Fin.tail u)
    have eq : err (Fin.tail s) (Fin.tail u)≤0 ↔ err (Fin.tail s) (Fin.tail u)=0:=⟨fun h=>le_antisymm h e,fun h=>h.le⟩
    by_cases h:s 0=1 <;> simp [h,le_max_of_le_right e,eq,ih,Fin.tail]
theorem margin_lt (s:Fin k→Fin 3) (u:Fin k→ℝ) (a:ℝ) :
    a<margin s u ↔ a<1 ∧ ∀i,(s i=0→a< -u i) ∧ (s i=2→a<u i) := by
  induction k with
  | zero=>simp [margin]
  | succ k ih=>
    by_cases h₀:s 0=0 <;> by_cases h₂:s 0=2 <;>
      simp [margin,h₀,h₂,lt_min_iff,ih,Fin.forall_fin_succ,Fin.tail] at * <;> try tauto
theorem signs_ok (s:Fin k→Fin 3) (u:Fin k→ℝ) :
    (∀i,sgn3 (u i)=s i) ↔ err s u=0 ∧ 0<margin s u := by
  rw [err_zero,margin_lt];constructor
  · intro h
    refine ⟨fun i e=>?_,zero_lt_one,fun i=>⟨fun e=>?_,fun e=>?_⟩⟩
    all_goals have he:=(h i).trans e; unfold sgn3 at he; split_ifs at he <;> try norm_num at he <;> first | linarith | exact lt_of_le_of_ne (le_of_not_gt (by assumption)) (Ne.symm (by assumption))
  rintro ⟨he,_,hp⟩ i
  generalize hx:s i=t
  fin_cases t
  · have hn:= (hp i).1 hx; simp [sgn3,show u i<0 by linarith]
  · simp [he i hx,sgn3]
  · have hp:=(hp i).2 hx;simp [sgn3,not_lt_of_ge hp.le,hp.ne']
theorem err_cont {X:Type} [TopologicalSpace X] (s:Fin k→Fin 3) (u:Fin k→X→ℝ) (h:∀i,Continuous (u i)) :
    Continuous (fun x=>err s (fun i=>u i x)) := by
  induction k with
  | zero=>exact continuous_const
  | succ k ih=>
    have H:=ih (Fin.tail s) (Fin.tail u) (fun i=>h i.succ)
    by_cases eq:s 0=1 <;> simp only [err,eq,ite_true,ite_false] <;> first | exact (h 0).abs.max H | exact continuous_const.max H
theorem margin_cont {X:Type} [TopologicalSpace X] (s:Fin k→Fin 3) (u:Fin k→X→ℝ) (h:∀i,Continuous (u i)) :
    Continuous (fun x=>margin s (fun i=>u i x)) := by
  induction k with
  | zero=>exact continuous_const
  | succ k ih=>
    have H:=ih (Fin.tail s) (Fin.tail u) (fun i=>h i.succ)
    by_cases e:s 0=0 <;> by_cases f:s 0=2 <;> simp only [margin,e,f,ite_true,ite_false] <;>
      first | exact (h 0).neg.min H | exact (h 0).min H | exact continuous_const.min H
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
