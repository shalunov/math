module
public import CapsuleOperations14
public import CharbonnelCellAlgebra14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Charbonnel
variable {A I:Type} {d n m:ℕ}

theorem Banked.inter {F G:A→Set (Space d)} (h:Banked F) (g:Banked G) : Banked (fun a=>F a∩G a) := by
  let diag:=fun (_:Fin 0→ℝ)=>{z:Space (d+d)|z∘Fin.castAdd d=z∘Fin.natAdd d}
  have sem:Format false diag:=by
    apply format_of;intro α U q z hq hz
    exact (Form.all _ (fun (i:Fin d)=>Uniform.eq (hz (i.castAdd d)) (hz (i.natAdd d)))).congr (fun _=>funext_iff.symm)
  have cl (q):IsClosed (diag q):=isClosed_eq (continuous_pi fun i=>continuous_apply (i.castAdd d)) (continuous_pi fun i=>continuous_apply (i.natAdd d))
  have B:=((h.cart g).closedCut sem cl (fun _=>0)).project (Fin.castAdd d)
  convert! B using 1
  funext a;ext z;constructor
  · rintro ⟨hf,hg⟩
    have hl:Fin.append z z ∘ Fin.castAdd d=z:=funext fun i=>Fin.append_left _ _ _
    have hr:Fin.append z z ∘ Fin.natAdd d=z:=funext fun i=>Fin.append_right _ _ _
    exact ⟨Fin.append z z,⟨⟨hl.symm ▸ hf,hr.symm ▸ hg⟩,hl.trans hr.symm⟩,hl⟩
  rintro ⟨v,⟨⟨hf,hg⟩,hd⟩,rfl⟩;refine ⟨hf,?_⟩;change v∘Fin.castAdd d∈G a;change v∘Fin.castAdd d=v∘Fin.natAdd d at hd;rwa [hd]

theorem alg_all (d:ℕ) : Format false (fun _:Fin 0→ℝ=>(univ:Set (Space d))) :=
  format_of fun _ _=>(Uniform.eq (Uniform.c 0) (Uniform.c 0)).congr (fun _=>by simp)
theorem alg_none (d:ℕ) : Format false (fun _:Fin 0→ℝ=>(∅:Set (Space d))) :=
  format_of fun _ _=>(Uniform.eq (Uniform.c 0) (Uniform.c 0)).neg.congr (fun _=>by simp)
theorem Banked.rel [Fintype I] {F:A→Set (Space n)} (h:Banked F)
    {R:(I→ℝ)→Space n→Space d→Prop} (H:Semirel R) (p:A→I→ℝ) : Banked (fun a=>relImage R (p a) (F a)) := by
  let D:=fun q:I→ℝ=>{v:Space (n+d)|R q (v∘Fin.castAdd d) (v∘Fin.natAdd n)}
  have hd:Format false D:=format_of (fun hq hz=>H hq (fun i=>hz (i.castAdd d)) (fun i=>hz (i.natAdd n)))
  have all:Banked (fun _:A=>(univ:Set (Space d))):=Banked.algebraic (alg_all d) (fun _=>0)
  have b:=((h.cart all).inter (Banked.algebraic hd p)).project (Fin.natAdd n)
  convert! b using 1
  funext a;ext z;constructor
  · rintro ⟨x,hx,rx⟩
    have hl:Fin.append x z ∘ Fin.castAdd d=x:=funext fun i=>Fin.append_left _ _ _
    have hr:Fin.append x z ∘ Fin.natAdd n=z:=funext fun i=>Fin.append_right _ _ _
    refine ⟨Fin.append x z,⟨⟨hl.symm ▸ hx,trivial⟩,?_⟩,hr⟩
    change R _ _ _;rwa [hl,hr]
  rintro ⟨v,⟨⟨hf,_⟩,hd⟩,rfl⟩;exact ⟨_,hf,hd⟩

theorem Positive.const {S:Set (Space d)} (h:Positive S) (A:Type):Banked (fun _:A=>S) := by
  obtain ⟨k,T,H⟩:=h;exact ⟨k,T,fun _=>H⟩
theorem Positive.alg [Fintype I] {F:(I→ℝ)→Set (Space d)} (h:Format false F) (q:I→ℝ) : Positive (F q) :=
  (Banked.algebraic h id).member q
theorem Positive.empty (d:ℕ) : Positive (∅:Set (Space d)):=Positive.alg (alg_none d) 0
theorem Positive.univ (d:ℕ) : Positive (univ:Set (Space d)):=Positive.alg (alg_all d) 0
theorem Positive.union {S T:Set (Space d)} (h:Positive S) (g:Positive T):Positive (S∪T) :=
  ((h.const Unit).union (g.const Unit)).member ()
theorem Positive.inter {S T:Set (Space d)} (h:Positive S) (g:Positive T):Positive (S∩T) :=
  ((h.const Unit).inter (g.const Unit)).member ()
theorem Positive.join {J:Type} [Fintype J] {F:J→Set (Space d)} (h:∀j,Positive (F j)) : Positive (⋃j,F j) := by
  classical
  have all (s:Finset J):Positive (⋃j∈s,F j) := by
    induction s using Finset.induction_on with
    | empty=>simpa using Positive.empty d
    | insert i s hi ih=>simpa using (h i).union ih
  simpa using all Finset.univ
theorem Positive.proj {S:Set (Space n)} (h:Positive S) (π:Fin d→Fin n) : Positive ((fun z:Space n=>z∘π) '' S) :=
  ((h.const Unit).project π).member ()
theorem Positive.pre {S:Set (Space d)} (h:Positive S) (π:Fin d→Fin n) : Positive ((fun z:Space n=>z∘π) ⁻¹' S) := by
  let R:=fun (_:Fin 0→ℝ) (z:Space d) (w:Space n)=>z=w∘π
  have f:Semirel R:=fun _ hz hw=>(Form.all _ (fun i=>Uniform.eq (hz i) (hw (π i)))).congr (fun _=>funext_iff.symm)
  have b:=((h.const Unit).rel f (fun _=>0)).member ()
  convert! b using 1;ext w;change w∘π∈S ↔ ∃z∈S,z=w∘π;simp
theorem positive_ops : Cell14.Ops (fun _ S=>Positive S) :=
  by
    constructor
    · exact Positive.univ
    · intro n A B ha hb;exact ha.inter hb
    · intro n J inst F h;exact Positive.join h
    · intro n d π S h;exact h.proj π
    · intro n d π S h;exact h.pre π
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
