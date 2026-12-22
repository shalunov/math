module
public import StrictIrredundantChamber16
public import StrictValuedPolyhedra16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.Tropical
variable {E J:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
theorem affine_essential (S:Submodule ℝ E) (a:J→E→L[ℝ]ℝ)(b:J→ℝ):
    ∃T:Finset J,(∀x∈S,(∀j∈T,a j x≤b j) ↔ ∀j,a j x≤b j) ∧
      ∀i∈T,∃y∈S,b i<a i y ∧ ∀j∈T,j≠i→a j y≤b j:=by
  classical
  let P (T:Finset J):Prop:=∀x∈S,(∀j∈T,a j x≤b j)→∀j,a j x≤b j
  obtain ⟨T,mt⟩:=exists_minimalFor_of_wellFoundedLT P Finset.card ⟨Finset.univ,by simp [P]⟩
  refine ⟨T,fun x hx=>⟨mt.prop x hx,fun h j _=>h j⟩,fun i it=>?_⟩
  by_contra! no
  have sm:P (T.erase i):=by
    intro y ys yes
    apply mt.prop y ys
    intro j jt
    by_cases eq:j=i
    · subst j;by_contra! pos
      obtain ⟨j,jt,ne,gt⟩:=no y ys pos
      exact (not_lt_of_ge (yes j (Finset.mem_erase.mpr ⟨ne,jt⟩))) gt
    exact yes j (Finset.mem_erase.mpr ⟨eq,jt⟩)
  exact mt.not_lt sm (Finset.card_erase_lt_of_mem it)
theorem offset_cell (S:Submodule ℝ E) (a:J→E→L[ℝ]ℝ)(b:J→ℝ)(bp:∀j,0<b j)(o:E):
    ∃P:Cell E,P.carrier={x|x-o∈S ∧ ∀j,a j (x-o)≤b j}:=by
  classical
  obtain ⟨T,rep,ess⟩:=affine_essential S a b
  let e:Fin (Fintype.card T)≃↥T:=(Fintype.equivFin T).symm
  let j:Fin (Fintype.card T)↪J:=e.toEmbedding.trans (Function.Embedding.subtype _)
  let P:Cell E:={
    o:=o
    S:=S
    m:=Fintype.card T
    a:=a∘j
    b:=b∘j
    pos:=fun _=>bp _
    facet:=fun k=>by
      obtain ⟨y,ys,h,all⟩:=ess (j k) (e k).property
      let t:=b (j k)/a (j k) y
      have ap:0<a (j k) y:=(bp _).trans h
      have tp:0<t:=div_pos (bp _) ap
      have lt:t<1:=(div_lt_one ap).mpr h
      refine ⟨t•y,S.smul_mem _ ys,?_,fun l ne=>?_⟩
      · change a (j k) (t•y)=b (j k);rw [map_smul,smul_eq_mul];exact div_mul_cancel₀ _ ap.ne'
      change a (j l) (t•y)<b (j l);rw [map_smul,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (all (j l) (e l).property (j.injective.ne ne)) tp.le).trans_lt (mul_lt_of_lt_one_left (bp _) lt)}
  refine ⟨P,?_⟩;ext x;constructor
  · rintro ⟨s,h⟩;refine ⟨s,(rep _ s).1 (fun i hi=>?_)⟩
    have eq:j (e.symm ⟨i,hi⟩)=i:=congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
    simpa only [P,Function.comp_apply,eq] using h (e.symm ⟨i,hi⟩)
  · rintro ⟨s,h⟩;exact ⟨s,fun i=>h (j i)⟩
/-- Even lower-dimensional feasible H-polyhedra have an honest intrinsic
irredundant cell. Every universally tight row is cut out before removing
redundancies. No full-dimensionality or strict feasibility assumption. -/
theorem polyhedron_cell (a:J→E→L[ℝ]ℝ)(b:J→ℝ)(non:∃x,∀j,a j x≤b j):
    ∃P:Cell E,P.carrier={x|∀j,a j x≤b j}:=by
  classical
  let H:=fun x:E=>∀j,a j x≤b j
  let U:=fun j:J=>∃x,H x ∧ a j x<b j
  have cen(T:Finset J):∃x,H x ∧ ∀j∈T,U j→a j x<b j:=by
    induction T using Finset.induction_on with
    | empty=>obtain ⟨x,h⟩:=non;exact ⟨x,h,by simp⟩
    | @insert i T _ ih=>
      obtain ⟨x,hx,sx⟩:=ih
      by_cases hi:U i
      · obtain ⟨y,hy,sy⟩:=hi
        let w:=(2⁻¹:ℝ)•(x+y)
        have eq(j):a j w=(a j x+a j y)/2:=by simp [w,smul_eq_mul];ring
        refine ⟨w,fun j=>by rw [eq];linarith [hx j,hy j],fun j hj uj=>?_⟩
        rw [eq];rcases Finset.mem_insert.mp hj with rfl|ht
        · linarith [hx j]
        · linarith [sx j ht uj,hy j]
      · exact ⟨x,hx,fun j hj uj=>sx j ((Finset.mem_insert.mp hj).resolve_left (fun eq=>hi (eq ▸ uj))) uj⟩
  obtain ⟨o,ho,strict⟩:=cen Finset.univ
  have fixed {x:E}(h:H x)(j:J)(no:¬U j):a j x=b j:=le_antisymm (h j) (not_lt.mp (fun g=>no ⟨x,h,g⟩))
  let S:Submodule ℝ E:=⨅j:{j:J//¬U j},(a j.val).ker
  let W:={j:J//U j}
  obtain ⟨P,eq⟩:=offset_cell S (fun j:W=>a j.val) (fun j=>b j.val-a j.val o) (fun j=>sub_pos.mpr (strict j.val (Finset.mem_univ _) j.property)) o
  refine ⟨P,eq.trans ?_⟩;ext x;constructor
  · rintro ⟨s,h⟩ j;by_cases uj:U j
    · have g:=h ⟨j,uj⟩;simp only [map_sub] at g;linarith
    · have g: a j (x-o)=0:=((Submodule.mem_iInf _).mp s) ⟨j,uj⟩
      rw [map_sub,fixed ho j uj] at g;linarith
  · intro h
    exact ⟨(Submodule.mem_iInf _).mpr (fun j=>by change a j.val (x-o)=0;rw [map_sub,fixed h _ j.property,fixed ho _ j.property,sub_self]),
      fun j=>by simp only [map_sub];linarith [h j.val]⟩
end EAC.Tropical
end
