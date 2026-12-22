module
public import Advances
public import Mathlib.Order.Minimal
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.Tropical
variable {E J:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype J]
def strictChamber (S:Submodule ℝ E) (a:J→E→L[ℝ]ℝ):Set E:={x|x∈S ∧ ∀i,a i x<0}
def weakChamber (S:Submodule ℝ E) (a:J→E→L[ℝ]ℝ):Set E:={x|x∈S ∧ ∀i,a i x≤0}

theorem chamber_closure (S:Submodule ℝ E) (a:J→E→L[ℝ]ℝ) {o:E} (ho:o∈strictChamber S a):
    closure (strictChamber S a)=weakChamber S a:=by
  apply Set.Subset.antisymm
  · have inc:strictChamber S a⊆weakChamber S a:=fun x hx=>⟨hx.1,fun i=>(hx.2 i).le⟩
    apply closure_minimal inc
    have eq:weakChamber S a=(S:Set E) ∩ ⋂i,{x|a i x≤0}:=by ext x;simp [weakChamber]
    rw [eq];exact S.closed_of_finiteDimensional.inter (isClosed_iInter fun i=>isClosed_le (a i).continuous continuous_const)
  intro z hz
  have c:Continuous (fun t:ℝ=>z+t•o):=continuous_const.add (continuous_id.smul continuous_const)
  have lim:Tendsto (fun t:ℝ=>z+t•o) (𝓝[>] 0) (𝓝 z):=by
    simpa using (c.continuousAt (x:=0)).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t pos
  refine ⟨S.add_mem hz.1 (S.smul_mem t ho.1),fun i=>?_⟩
  rw [map_add,map_smul,smul_eq_mul];exact add_neg_of_nonpos_of_neg (hz.2 i) (mul_neg_of_pos_of_neg pos (ho.2 i))

theorem essential_family (S:Submodule ℝ E) (a:J→E→L[ℝ]ℝ):
    ∃T:Finset J,(∀x∈S,(∀j∈T,a j x≤0) ↔ ∀j,a j x≤0) ∧
      ∀i∈T,∃y∈S,0<a i y ∧ ∀j∈T,j≠i→a j y≤0:=by
  classical
  let P (T:Finset J):Prop:=∀x∈S,(∀j∈T,a j x≤0)→∀j,a j x≤0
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

theorem facet_vector (S:Submodule ℝ E) (a:J→E→L[ℝ]ℝ) (T:Finset J) (i:J) {o y:E}
    (oS:o∈S) (yS:y∈S) (neg:∀j,a j o<0) (pos:0<a i y) (all:∀j∈T,j≠i→a j y≤0):
    ∃v∈S,a i v= -(a i o) ∧ ∀j∈T,j≠i→a j v< -(a j o):=by
  let t:= -(a i o)/(a i y-a i o)
  have den:0<a i y-a i o:=sub_pos.mpr ((neg i).trans pos)
  have tp:0<t:=div_pos (neg_pos.mpr (neg i)) den
  have to1:t<1:=(div_lt_one den).mpr (by linarith)
  refine ⟨t•(y-o),S.smul_mem _ (S.sub_mem yS oS),?_,fun j jt ne=>?_⟩
  · rw [map_smul,smul_eq_mul,map_sub];exact div_mul_cancel₀ _ den.ne'
  rw [map_smul,smul_eq_mul,map_sub]
  calc t*(a j y-a j o) ≤ t*(-(a j o)):=mul_le_mul_of_nonneg_left (by linarith [all j jt ne]) tp.le
       _ < -(a j o):=mul_lt_of_lt_one_left (neg_pos.mpr (neg j)) to1

/-- An honest irredundant cell on the original ambient space. The facet index
is an injection into the *supplied signed forms*: its supporting normal and
sign, the actual zero hyperplane, and the offset from o are kept exactly. -/
theorem chamber_cell (S:Submodule ℝ E) (a:J→E→L[ℝ]ℝ) (o:E) (ho:o∈strictChamber S a):
    ∃P:Cell E,∃j:Fin P.m ↪ J,P.o=o ∧ P.S=S ∧ P.a=a∘j ∧
      (∀k,P.b k= -a (j k) o) ∧ P.carrier=closure (strictChamber S a):=by
  classical
  obtain ⟨T,rep,ess⟩:=essential_family S a
  let e:Fin (Fintype.card T)≃↥T:=(Fintype.equivFin T).symm
  let j:Fin (Fintype.card T) ↪ J:=e.toEmbedding.trans (Function.Embedding.subtype _)
  let P:Cell E:={
    o:=o
    S:=S
    m:=Fintype.card T
    a:=a∘j
    b:=fun k=> -(a (j k) o)
    pos:=fun k=>neg_pos.mpr (ho.2 _)
    facet:=fun k=>by
      obtain ⟨y,ys,pos,all⟩:=ess (j k) (e k).property
      obtain ⟨v,vs,eq,strict⟩:=facet_vector S a T (j k) ho.1 ys ho.2 pos all
      exact ⟨v,vs,eq,fun l ne=>strict (j l) (e l).property (j.injective.ne ne)⟩}
  refine ⟨P,j,rfl,rfl,rfl,fun _=>rfl,?_⟩
  rw [chamber_closure S a ho]
  ext x;constructor
  · rintro ⟨sub,all⟩
    change x-o∈S at sub
    have xs:x∈S:=by simpa using S.add_mem sub ho.1
    refine ⟨xs,(rep x xs).mp (fun i it=>?_)⟩
    let k:=e.symm ⟨i,it⟩
    have eq:j k=i:=congrArg Subtype.val (e.apply_symm_apply ⟨i,it⟩)
    have w:=all k;change a (j k) (x-o)≤ -a (j k) o at w;rw [eq,map_sub] at w;linarith
  · rintro ⟨xs,all⟩;refine ⟨S.sub_mem xs ho.1,fun k=>?_⟩
    change a (j k) (x-o)≤ -a (j k) o;rw [map_sub];linarith [all (j k)]
end EAC.Tropical
end
