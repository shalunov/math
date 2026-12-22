module
public import StrictTorusTranslate16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {n d k m q:ℕ} {B:Set (Vec k)}
theorem normalized_toric (V:HExp q (n+1) m) (c:Vec m) (j:Fin m) (nz:c j≠0):
    toricSupport V (ratio c j)=toricSupport V c:=by
  have eq:ratio c j=(c j)⁻¹ • c:=by ext;simp [ratio,div_eq_inv_mul]
  simp only [toricSupport,eq,heval_smul_support _ _ _ (inv_ne_zero nz)]
theorem toric_scaled_nonempty (V:HExp q (n+1) m) (c:Vec m) (D:Vec (n+1)) (nd:∀i,D i≠0)
    (one:D 0=1) (ne:(toricSupport V c).Nonempty):(toricSupport V (scaledRecord V c D)).Nonempty:=by
  obtain ⟨p,_,tp,ht⟩:=ne
  let y:Vec n:=fun i=>D i.succ*p.2 i
  have ez:diagV D (Fin.cons 1 p.2)=Fin.cons 1 y:=by funext j;exact Fin.cases (by simp [diagV,one]) (fun _=>rfl) j
  exact ⟨(0,y),rfl,fun i=>mul_ne_zero (nd _) (tp i),ez ▸ (scaled_support V c D nd _).mpr ht⟩

/-- The ACTUAL complex limiting main support has a torus point and contains
the full one-sided tangent cone of the retained valued cell in its Laurent
tropicalization. Only the cell's membership in the explicit valued support is
assumed, not a lifting theorem for an initial degeneration or completeness of
its projective incidence. This uses the original family's pinned Chow records. -/
theorem FrozenBank.retained_fan {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (inj:Function.Injective C.data.w) (Y:Set (Vec (k+n)))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (P:Tropical.Cell (Space n)) (support:P.carrier⊆valuedSupport C.data.w C.residue (fun i=>(C.order i:ℝ)))
    (w:Fin n→ℚ) (hw:(fun i=>(w i:ℝ))∈P.carrier) (δ:Space n) (idn:C.s=ratio (C.translateRecord w δ) C.pivot):
    (toricSupport C.data.w C.s).Nonempty ∧ ∀u:Space n,u∈P.S→
       (∀j,P.active (fun i=>(w i:ℝ)) j→P.a j u≤0)→u∈Trop (toricSupport C.data.w C.s):=by
  obtain ⟨pivot,good⟩:=C.incidence inj Y valid lim time
  let D:=faceDir δ 0
  let b:=C.initial w
  let H:=scaledRecord C.data.w b D
  have form:C.s=ratio H C.pivot:=by rw [idn,C.translate_scaled]
  have nz:H C.pivot≠0:=by
    intro hz
    have eq:=congrFun form C.pivot
    rw [pivot,ratio,hz,zero_div] at eq;exact one_ne_zero eq
  have eq:toricSupport C.data.w C.s=toricSupport C.data.w H:=form ▸ normalized_toric _ H _ nz
  have un:incidenceComplete C.data.w b:=(scale_iff_complete _ _ _).mp ((complete_ratio _ H C.pivot nz).mp (form ▸ good))
  have bn:b≠0:=by
    intro z;apply nz
    change scaledRecord C.data.w b D C.pivot=0
    simp [z,scaledRecord]
  have proj:(toricSupport C.data.w b).Nonempty:=by
    change (toricSupport C.data.w (C.initial w)).Nonempty
    rw [C.initial_restrict];exact support hw
  rw [eq]
  refine ⟨toric_scaled_nonempty _ b D (fun _=>Complex.exp_ne_zero _) (face_dir_zero ..) proj,fun u hu inw=>?_⟩
  apply support_translate_trop C.data.w b D (fun _=>Complex.exp_ne_zero _) (face_dir_zero ..)
  change u∈Trop (toricSupport C.data.w (C.initial w))
  change incidenceComplete C.data.w (C.initial w) at un
  change C.initial w≠0 at bn
  rw [C.initial_restrict] at un bn ⊢
  exact valued_tangent _ inj _ _ P support _ hw un bn u hu inw
end EAC.ResultI.Phase15
end
