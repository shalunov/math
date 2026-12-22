module
public import StrictGraphFreezeDensity15
public import StrictActualPurity15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone.Freeze15
open Return14 Hol
variable {a d h m:ℕ} {J:Type} [Fintype J]
theorem FinitePole.punctured_congr {f g:Vec (d+1)→ℂ} {x:Vec (d+1)} (a:FinitePole f x)
    (e:∀ᶠ z in 𝓝 x,z 0≠0→g z=f z):FinitePole g x:=by
  obtain ⟨k,u,au,eq⟩:=a;refine ⟨k,u,au,?_⟩
  filter_upwards [eq,e] with z he hz z0;rw [hz z0];exact he z0
theorem restrict_nearby_slices (v:Fin d→ℝ) (P:Vec (d+1)→Prop) (near:∀ᶠ z in 𝓝 (center v),P z):
    ∀ᶠ t in 𝓝[≠](0:ℂ),∀ᶠ b in 𝓝 (imagCenter v),P (slice t b):=by
  obtain ⟨O,sub,op,atO⟩:=mem_nhds_iff.mp near
  have ct:Tendsto (fun t=>slice t (imagCenter v)) (𝓝 0) (𝓝 (center v)):=slice_center v ▸ (scale_cont (imagCenter v)).continuousAt.tendsto
  filter_upwards [(ct.eventually (op.mem_nhds atO)).filter_mono nhdsWithin_le_nhds] with t ht
  filter_upwards [(slice_cont t).continuousAt.preimage_mem_nhds (op.mem_nhds ht)] with b hb;exact sub hb

theorem factor_affine_base (S:Set (Vec a)) (prime:ClosedPrime S) (V:Set (Vec ((a+h)+m)))
    (physical:∀z∈V,firstBlock (firstBlock z:Vec (a+h))∈S):
    ∀b∈affineBase (a:=a+h) V,firstBlock b∈S:=by
  intro b hb;apply prime.2.1;intro f pf van
  apply hb (f ∘ firstBlock) (pf.comp _ (fun i=>Poly.x (i.castAdd h)))
  rintro _ ⟨z,hz,rfl⟩;exact van _ (physical z hz)

/-- O1 for the actual graph chart, with simultaneous main and mixed
records. Joint finite poles are required only on additive coordinates;
the selected bounded phases extend analytically, so their exponentials
have no pole. Base dominance is proved from the small nonzero sheets. -/
theorem freeze_graph_records (S:Set (Vec a)) (prime:ClosedPrime S) (upper:¬AtLeast S id (d+1))
    (B:Set (Vec (a+h))) (factor:∀u∈B,firstBlock u∈S)
    (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (v:Fin d→ℝ) (Z:Fin h→MvPolynomial (Fin a) ℂ)
    (free:∀r:Row h,r≠0→∀c:ℂ,∃s∈S,(∑i,r i • eval s (Z i))≠c)
    (X:Vec (d+1)→Vec a) (U:Fin h→Vec (d+1)→ℂ)
    (pole:∀i,FinitePole (fun z=>X z i) (center v)) (an:∀i,AnalyticAt ℂ (U i) (center v))
    (physical:∀ᶠ z in 𝓝 (center v),z 0≠0→
      baseSlot B (τ z)=Fin.append (X z) (fun j=>Complex.exp (U j z)) ∧ ∀j, U j z=eval (X z) (Z j))
    (chart:∃ᶠ t in 𝓝[≠](0:ℂ),
      (∀i,AnalyticAt ℂ (fun b=>X (slice t b) i) (imagCenter v)) ∧
      (∀ᶠ b in 𝓝 (imagCenter v),X (slice t b)∈S) ∧
      ∃q:Fin d→MvPolynomial (Fin a) ℂ,∀i,(fun b=>eval (X (slice t b)) (q i))=ᶠ[𝓝 (imagCenter v)](fun b=>b i))
    (A Q:J→CoordRing B) (nq:∀j,Q j≠0) (c:CoordRing B) (nc:c≠0):
    ∃k:J→ℤ,∃u:J→Vec (d+1)→ℂ,∃ᶠ b in 𝓝 v,∀ᶠ x in 𝓝 (center b),CoefficientsOn τ A Q c x k u:=by
  apply freeze_normalized_records τ v _ _ A Q nq c nc
  · intro i;cases i using Fin.addCases with
    | left i=>
      apply (pole i).punctured_congr
      filter_upwards [physical] with z hz z0
      have e:=congrFun (hz z0).1 (i.castAdd h);simpa [baseSlot] using e
    | right j=>
      apply (FinitePole.of_analytic (an j).cexp).punctured_congr
      filter_upwards [physical] with z hz z0
      have e:=congrFun (hz z0).1 (j.natAdd a);simpa [baseSlot] using e
  · apply graph_freeze_density S prime upper B factor τ v Z free
    apply (chart.and_eventually ((restrict_nearby_slices v _ physical).and self_mem_nhdsWithin)).mono
    rintro t ⟨⟨a,i,q⟩,here,nt⟩
    refine ⟨fun b=>X (slice t b),a,i,q,?_⟩
    filter_upwards [here] with b hb
    have ne:slice t b 0≠0:=nt
    obtain ⟨e,v⟩:=hb ne
    rw [e];congr 1;funext j;rw [v]

end EAC.ResultI.StrictCone.Freeze15
end
