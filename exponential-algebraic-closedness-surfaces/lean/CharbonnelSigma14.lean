module
public import CharbonnelGrammar14
public import PfaffCompactBank14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.Generic14 Many14
variable {X Y S I:Type} [TopologicalSpace X] [TopologicalSpace Y] {n k m d:ℕ}

theorem sigma_inter [T2Space X] {A B:Set X} (ha:IsSigmaCompact A) (hb:IsSigmaCompact B) :
    IsSigmaCompact (A∩B) := by
  obtain ⟨C,hC,rfl⟩:=ha;obtain ⟨D,hD,rfl⟩:=hb
  simp only [iUnion_inter,inter_iUnion];apply isSigmaCompact_iUnion;intro i
  exact isSigmaCompact_iUnion_of_isCompact _ (fun j=>(hC j).inter_right (hD i).isClosed)
theorem sigma_prod {A:Set X} {B:Set Y} (ha:IsSigmaCompact A) (hb:IsSigmaCompact B) :
    IsSigmaCompact (A×ˢB) := by
  obtain ⟨C,hC,rfl⟩:=ha;obtain ⟨D,hD,rfl⟩:=hb
  simp only [iUnion_prod_const,prod_iUnion];apply isSigmaCompact_iUnion;intro i
  exact isSigmaCompact_iUnion_of_isCompact _ (fun j=>(hC j).prod (hD i))
theorem sigma_bank (e:Fin k→Bool) (j:Fin k→Fin n) {F:(I→ℝ)→Set (Space (n+k))}
    (hf:Format false F) (q:I→ℝ) : IsSigmaCompact {w|lift e j w∈F q} := by
  obtain ⟨T,hT⟩:=raw_capsule e j hf (id:Fin n→Fin n)
  have h: IsSigmaCompact ((fun w:Space n=>w∘id) '' {w|lift e j w∈F q}) :=
    ⟨_,fun i=>T.cp _,(hT q).2.symm⟩
  simpa using h
theorem sigma_format {F:(I→ℝ)→Set (Space n)} (hf:Format false F) (q:I→ℝ) :
    IsSigmaCompact (F q) := by
  have eq (w:Space n):lift (Fin.elim0:Fin 0→Bool) (Fin.elim0:Fin 0→Fin n) w=w:=by
    funext j;exact Fin.append_left w _ j
  simpa only [eq,ofPred_mem_eq] using sigma_bank (Fin.elim0:Fin 0→Bool) (Fin.elim0:Fin 0→Fin n) hf q
theorem sigma_relImage {R:(I→ℝ)→Space n→Space m→Prop} (hR:Semirel R) {B:Set (Space n)}
    (hb:IsSigmaCompact B) (q:I→ℝ):IsSigmaCompact (relImage R q B) := by
  let pair:=fun z:Space n×Space m=>stack m z.2 z.1
  have ct (m:ℕ) : Continuous (fun z:Space n×Space m=>stack m z.2 z.1) := by
    induction m with
    | zero=>exact continuous_fst
    | succ m ih=>
      have htail:Continuous (fun z:Space n×Space (m+1)=>(z.1,Fin.tail z.2)):=continuous_fst.prodMk
        (continuous_pi (fun i=>(continuous_apply i.succ).comp continuous_snd))
      apply continuous_pi;intro i;cases i using Fin.cases with
      | zero=>change Continuous (fun z:Space n×Space (m+1)=>z.2 0);exact (continuous_apply (0:Fin (m+1))).comp continuous_snd
      | succ j=>exact (continuous_apply j).comp (ih.comp htail)
  let D (q:I→ℝ):={w:Space (n+m)|R q (dropB n m w) (takeB n m w)}
  have hd:Format false D:=by
    apply format_of;intro α U a w ha hw
    apply hR ha
    · intro i;obtain ⟨j,hj⟩:=drop_coord m i;simp only [hj];exact hw j
    intro i;obtain ⟨j,hj⟩:=take_coord (n:=n) i;simp only [hj];exact hw j
  have cb: IsSigmaCompact (pair '' (B×ˢ(univ:Set (Space m)))):=(sigma_prod hb isSigmaCompact_univ).image_of_continuousOn (ct m).continuousOn
  have cv:=sigma_inter cb (sigma_format hd q)
  have hc:Continuous (takeB n m):=continuous_pi fun i=>by obtain ⟨j,hj⟩:=take_coord (n:=n) i;simp only [hj];exact continuous_apply j
  convert! (cv.image_of_continuousOn hc.continuousOn) using 1; symm
  ext y;constructor
  · rintro ⟨w,⟨⟨⟨x,v⟩,⟨hx,_⟩,rfl⟩,hr⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    change R q (dropB n m (stack m v x)) (takeB n m (stack m v x)) at hr
    simpa only [pair,drop_stack,take_stack] using hr
  rintro ⟨x,hx,hr⟩
  exact ⟨stack m y x,⟨⟨(x,y),⟨hx,trivial⟩,rfl⟩,by change R _ _ _;simpa only [drop_stack,take_stack] using hr⟩,take_stack ..⟩
theorem Description.sigma {B:S→Set (Space n)} (h:Description S B) (s:S):IsSigmaCompact (B s) := by
  induction h with
  | bank f e j p=>exact sigma_bank e j f _
  | close _ _=>exact isSigmaCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  | rel f _ q ih=>exact sigma_relImage f ih _
  | union _ ih=>exact isSigmaCompact_iUnion _ ih
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
