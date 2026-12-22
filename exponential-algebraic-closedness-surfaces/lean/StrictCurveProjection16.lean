module
public import StrictCurveSigns16
public import StrictAtlasFan16
public import StrictCharacterBasis14
public import StrictTropDetect14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n:ℕ} {W:Set (Point n)}
theorem curve_integer_model (fib:Model W 1) (N:Space n):∃b:Row n,∀w∈Trop W,
    (wt b w<0↔pairing N w<0)∧(wt b w=0↔pairing N w=0):=by
  classical
  let f:Fin 0→Vec n→ℂ:=Fin.elim0
  have live(i:Fin n⊕Fin 0):∃p∈W,marks f i p.2≠0:=by
    cases i with
    | inl i=>obtain ⟨p,mem⟩:=fib.irred.1;exact ⟨p,mem,fib.closed.1 _ mem i⟩
    | inr i=>exact i.elim0
  obtain ⟨S,cov⟩:=global_signed_gen fib (marks f) (fun i=>by cases i with | inl j=>exact .x j | inr j=>exact j.elim0) live
  let I:Type:={c:SignedChart W (marks f) 1//c∈S}
  let A(i:I)(j:Fin n):ℤ:=atlasOrder i.val j 0
  obtain ⟨b,sign⟩:=integer_matching_signs A N
  refine ⟨b,?_⟩
  intro w hw;obtain ⟨c,mem,t,et⟩:=span_cover fib S cov w hw
  let i:I:=⟨c,mem⟩
  let r:Space n:=fun j=>(A i j:ℝ)
  have eq:w=t 0 • r:=by
    rw [←et];funext j;rw [realRows_coord];simp [wt,A,i,r,mul_comm]
  have pair:pairing N (t 0 • r)=t 0*pairing N r:=by
    simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;ring
  have s0:=sign i
  change (wt b r<0 ↔pairing N r<0) ∧(wt b r=0↔pairing N r=0) at s0
  have spos:(0<wt b r ↔ 0<pairing N r):=by rcases s0 with ⟨l,e⟩;grind
  rw [eq,wt_smul,pair];simp only [mul_neg_iff,mul_eq_zero,s0.1,s0.2,spos,iff_self,and_self]

theorem scalar_tropical_onto (fib:Model W 1) (N:Space n) (live:∃w∈Trop W,pairing N w≠0):
    (∃u∈Trop W,pairing N u<0) ∧ ∃v∈Trop W,0<pairing N v:=by
  classical
  obtain ⟨b,sg⟩:=curve_integer_model fib N
  obtain ⟨w,hw,nw⟩:=live
  let M:Rows 1 n:=fun _=>b
  have nc:∀x:ℂ,∃p∈W,chi b p.2≠x:=by
    by_contra! h
    exact nw ((sg w hw).2.mp (((constant_iff_trop_annihilator fib.closed fib.irred fib.codim.2 b).mp h) w hw))
  have dom:Dominant W (fun p=>monMap M p.2):=by
    apply with_generic fib.irred;intro K _ _ _ g hg
    apply dominant_of_independent hg
    have e:=single_independence fib.closed hg M (.inr 0) nc
    exact (algebraicIndependent_unique_type_iff).mpr (algebraicIndependent_unique_type_iff.mp e)
  have onto:=tropical_character_surjective fib.closed fib.irred fib.codim.2 M dom
  have all (r:ℝ):∃z∈Trop W,wt b z=r:=by
    obtain ⟨z,hz,eq⟩:=show (fun _:Fin 1=>r)∈(realRows M) '' Trop W from onto ▸ trivial
    exact ⟨z,hz,(realRows_coord M z 0).symm.trans (congrFun eq 0)⟩
  obtain ⟨z,hz,ez⟩:=all (-1);obtain ⟨v,hv,ev⟩:=all 1
  refine ⟨⟨z,hz,(sg z hz).1.mp (by rw [ez];norm_num)⟩,v,hv,?_⟩
  have h:=sg v hv;rw [ev] at h;rcases h with ⟨neg,zero⟩;grind
end EAC.ResultI.Phase15
end
