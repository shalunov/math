module
public import ECCountTameAtlasArea16
public import WeightedPerturbedFibre16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Function
namespace EAC.ResultI.Weighted15
open EAC.ResultI.Count Count.HP Count.HP.Local Phase15 EACJensen16 EACJensen16.Raw16
variable {m p:ℕ}
def Readable (ψ:Vec m→ℂ→ℂ):Prop:=∀{X:Type}{U:Set (X→ℂ)}{z:X→Vec m}{g:X→ℂ},
  (∀i,Expr true U (fun a=>z a i))→Expr true U g→Expr true U (fun a=>ψ (z a) (g a))

def observed (R:CR (p+1)→CR m→Prop)(ψ:Vec m→ℂ→ℂ)(q:CR (p+1))(x:CR m):Prop:=
  ∃g:Vec 1,R (encode (Fin.cons (g 0) (Fin.tail (decode q)))) x ∧ ψ (decode x) (g 0)=(decode q) 0
theorem observed_coded {R:CR (p+1)→CR m→Prop}(fmt:codedFibres R){ψ:Vec m→ℂ→ℂ}(rd:Readable ψ):
    codedFibres (observed R ψ):=by
  intro X U q v hq hv
  apply complex_ex (P:=fun x g=>R (encode (Fin.cons (g 0) (Fin.tail (decode (q x))))) (v x) ∧ ψ (decode (v x)) (g 0)=(decode (q x)) 0)
  let g:Expr true (extra U 1) (fun x=>x.2.1 0):=.var (.inr ⟨.inl 0,rfl⟩)
  apply Form.conj
  · apply fmt _ (fun j=>ec_old (hv j) _);apply encode_form;intro j;cases j using Fin.cases with
    | zero=>exact g
    | succ j=>exact ec_old (code_form hq j.succ) _
  · exact Form.eq (rd (fun j=>ec_old (code_form hv j) _) g) (ec_old (code_form hq 0) _)

theorem observed_value {R:CR (p+1)→CR m→Prop}(q:Vec p)(x:Vec m)(v:ℂ)(P:Prop)
    (h:∀w:ℂ,R (encode (Fin.cons w q)) (encode x)↔ P ∧ v=w)
    (ψ:Vec m→ℂ→ℂ)(t:ℂ):
    observed R ψ (encode (Fin.cons t q)) (encode x) ↔ P ∧ ψ x v=t:=by
  simp only [observed,decoded,Fin.tail_cons,Fin.cons_zero]
  constructor
  · rintro ⟨g,eq,ht⟩;obtain ⟨root,vg⟩:=(h _).mp eq;exact ⟨root,vg ▸ ht⟩
  · rintro ⟨root,ht⟩;exact ⟨fun _=>v,(h _).mpr ⟨root,rfl⟩,ht⟩

theorem readable_coord (i:Fin m):Readable (fun z _=>z i):=fun z _=>z i
def anglePair (i:Fin m)(a k:ℂ)(z:Vec m)(g:ℂ):ℂ:=
  ((a*z i).re:ℂ)+(Complex.arg (k*g):ℂ)*Complex.I
theorem readable_angle (i:Fin m)(a k:ℂ):Readable (anglePair i a k):=by
  intro X U z g hz hg
  unfold anglePair
  simp_rw [←Complex.log_im]
  exact ((Expr.mul (.const a) (hz i)).re).add ((im_form ((Expr.mul (.const k) hg).log rfl)).mul (.const Complex.I))

variable {X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
theorem regular_fibre_iso {R:Space p→Space m→Prop}{u:X→Space p}{f:X→X}{χ:X→Space m}{v:X}
    (e:Space m→X)(left:e (χ v)=v)(ec:ContinuousAt e (χ v))
    (hit:R (u (f v)) (χ v))
    (graph:∀ᶠ x in 𝓝 (χ v), R (u (f v)) x→ x=χ (e x) ∧ f (e x)=f v)
    (sm:ContDiffAt ℝ 1 f v)(ne:(fderiv ℝ f v).det≠0):isoF R (u (f v)) (χ v):=by
  let A: X ≃L[ℝ] X:=(fderiv ℝ f v).toContinuousLinearEquivOfDetNeZero ne
  have ha:HasFDerivAt f (A:X→L[ℝ]X) v:=by
    rw [show (A:X→L[ℝ]X)=fderiv ℝ f v from ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero ..]
    exact (sm.differentiableAt one_ne_zero).hasFDerivAt
  let l:=sm.toOpenPartialHomeomorph f ha one_ne_zero
  have vin:v∈l.source:=sm.mem_toOpenPartialHomeomorph_source ha one_ne_zero
  have ev:Tendsto e (𝓝 (χ v)) (𝓝 v):=by simpa only [left] using ec.tendsto
  obtain ⟨r,rp,near⟩:=Metric.mem_nhds_iff.mp (graph.and (ev.eventually (l.open_source.mem_nhds vin)))
  refine ⟨hit,r,rp,?_⟩;intro x bx h
  obtain ⟨hx,inside⟩:=near ((box_iff rp).mp bx)
  obtain ⟨eq,val⟩:=hx h
  exact eq.trans (congrArg χ (l.injOn inside vin val))
end EAC.ResultI.Weighted15
end


