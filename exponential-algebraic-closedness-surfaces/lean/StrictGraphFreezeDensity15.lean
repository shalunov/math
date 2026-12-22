module
public import StrictActualGraphDensity15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone.Freeze15.Hol
open Return14
variable {a d h:ℕ}

def shuffle (P:MvPolynomial (Fin (a+h)) ℂ):MvPolynomial (Fin h) (MvPolynomial (Fin a) ℂ):=
  aeval (Fin.append (fun j:Fin a=>C (X j)) (fun j:Fin h=>X j)) P
theorem shuffle_eval (P:MvPolynomial (Fin (a+h)) ℂ) (s:Vec a) (y:Vec h):
    eval₂ (eval s) y (shuffle P)=eval (Fin.append s y) P:=by
  have atom (j:Fin (a+h)):eval₂ (eval s) y ((Fin.append (fun i:Fin a=>C (X i)) (fun i:Fin h=>X i)) j)=Fin.append s y j:=by
    cases j using Fin.addCases <;> simp
  induction P using MvPolynomial.induction_on with
  | C c=>simp [shuffle]
  | add P Q hp hq=>simp only [shuffle,map_add,eval₂_add] at *;rw [hp,hq]
  | mul_X P j hp=>simp only [shuffle,map_mul,eval₂_mul,aeval_X,eval_X] at *;rw [hp,atom]

def slice (t:ℂ) (b:Vec d):Vec (d+1):=Fin.cons t b
theorem slice_cont (t:ℂ):Continuous (slice (d:=d) t):=by
  apply continuous_pi;intro i;cases i using Fin.cases with
  | zero=>exact continuous_const
  | succ i=>exact continuous_apply i
theorem scale_cont (b:Vec d):Continuous (fun t=>slice t b):=by
  apply continuous_pi;intro i;cases i using Fin.cases with
  | zero=>exact continuous_id
  | succ i=>exact continuous_const
theorem slice_center (v:Fin d→ℝ):slice 0 (imagCenter v)=center v:=by
  ext i;cases i using Fin.cases <;> simp [slice,center]

/-- Exact density premise of freeze_normalized_records and chow_O1. For
each arbitrarily small nonzero t one honest analytic graph chart suffices:
it recovers its d parameters by regular functions, and its selected phases
are integral-free modulo constants on the original additive variety. -/
theorem graph_freeze_density (S:Set (Vec a)) (prime:ClosedPrime S) (upper:¬AtLeast S id (d+1))
    (B:Set (Vec (a+h))) (factor:∀b∈B,(fun i=>b (Fin.castAdd h i))∈S)
    (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (v:Fin d→ℝ) (Z:Fin h→MvPolynomial (Fin a) ℂ)
    (free:∀r:Row h,r≠0→∀c:ℂ,∃s∈S,(∑i,r i • eval s (Z i))≠c)
    (charts:∃ᶠ t in 𝓝[≠](0:ℂ),∃X:Vec d→Vec a,
      (∀i,AnalyticAt ℂ (fun b=>X b i) (imagCenter v)) ∧ (∀ᶠ b in 𝓝 (imagCenter v),X b∈S) ∧
      (∃q:Fin d→MvPolynomial (Fin a) ℂ,∀i,(fun b=>eval (X b) (q i))=ᶠ[𝓝 (imagCenter v)](fun b=>b i)) ∧
      ∀ᶠ b in 𝓝 (imagCenter v),baseSlot B (τ (slice t b))=Fin.append (X b) (fun i=>Complex.exp (eval (X b) (Z i)))) :
    ∀U∈𝓝 (center v),∀c:CoordRing B,(∀z∈U,z 0≠0→τ z c=0)→∀u,∀hu:u∈B,atPoint B u hu c=0:=by
  intro U mem c van u hu
  obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective c
  obtain ⟨O,OU,op,hat⟩:=mem_nhds_iff.mp mem
  have near:∀ᶠ t in 𝓝[≠](0:ℂ),slice t (imagCenter v)∈O:=by
    have cont: Tendsto (fun t=>slice t (imagCenter v)) (𝓝 0) (𝓝 (center v)):=slice_center v ▸ (scale_cont (imagCenter v)).continuousAt.tendsto
    exact (cont.eventually (op.mem_nhds hat)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨⟨X,ax,inside,⟨q,co⟩,coords⟩,ht,nt⟩⟩:=(charts.and_eventually (near.and self_mem_nhdsWithin)).exists
  have n0:t≠0:=nt
  have vP:∀ᶠ b in 𝓝 (imagCenter v),eval₂ (eval (X b)) (fun i=>Complex.exp (eval (X b) (Z i))) (shuffle P)=0:=by
    filter_upwards [coords,(slice_cont t).continuousAt.preimage_mem_nhds (op.mem_nhds ht)] with b eq hb
    rw [shuffle_eval,←eq,←baseSlot_poly]
    exact van _ (OU hb) (by simpa [slice] using n0)
  have all:=graph_dense (imagCenter v) S X ax inside prime upper q co Z free (shuffle P) vP
  have result:=all (fun i=>u (Fin.castAdd h i)) (factor u hu) (fun i=>u (Fin.natAdd a i))
  rw [shuffle_eval,Fin.append_castAdd_natAdd] at result
  change aeval u P=0
  rwa [aeval_eq_eval]

end EAC.ResultI.StrictCone.Freeze15.Hol
end
