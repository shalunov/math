module
public import StrictExactTropBox16
public import StrictPhaseCompact16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n q m:ℕ} {W:Set (Point n)}
theorem exact_closed_box (cl:ClosedG W) (fix:∀p∈W,p.1=0) {u:Space n} (hu:u∈Trop W):
    ∃M:ℝ,∀t:ℝ,0≤t→∃p∈W,‖logvec p.2-t • u‖≤M:=by
  obtain ⟨C,cp,cover⟩:=finite_closed_components W cl
  rw [cover,trop_finite_union C (fun A=>A) (fun A ha=>(cp _ ha).1.1)] at hu
  obtain ⟨A,ma,ua⟩:=mem_iUnion₂.mp hu
  have sub:A⊆W:=fun p hp=>cover ▸ mem_iUnion₂.mpr ⟨_,ma,hp⟩
  have up:¬AtLeast A Prod.snd (n+1):=by
    rintro ⟨e,_⟩;have h:=Fintype.card_le_of_injective _ e.injective;simp at h
  obtain ⟨d,_,fib⟩:=intrinsic_model (cp _ ma).1 (cp _ ma).2 ⟨0,fun p hp=>fix p (sub hp)⟩ up
  obtain ⟨M,b⟩:=exact_box fib ua
  exact ⟨M,fun t ht=>by obtain ⟨p,h,e⟩:=b t ht;exact ⟨p,sub h,e⟩⟩

theorem tropical_face (V:HExp q (n+1) m) {c:Vec m} (nz:c≠0) {u:Space n} (hu:u∈Trop (toricSupport V c)):
    (toricSupport V (inCoeff c (costDir V u))).Nonempty:=by
  obtain ⟨M,all⟩:=exact_closed_box (toric_support_closed V c) (fun _ hp=>hp.1) hu
  choose p pw bd using fun j:ℕ=>all (rayTime j) (show 0≤rayTime j by unfold rayTime;positivity)
  let z(j:ℕ):Vec n:=fun i=>(Real.exp (-rayTime j*u i):ℂ)*(p j).2 i
  have realz (j:ℕ) (i:Fin n):Real.log ‖z j i‖=logvec (p j).2 i-rayTime j*u i:=by
    have pn:‖(p j).2 i‖≠0:=norm_ne_zero_iff.mpr ((pw j).2.1 i)
    change Real.log ‖(Real.exp (-rayTime j*u i):ℂ)*(p j).2 i‖=_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_mul (Real.exp_ne_zero _) pn,Real.log_exp]
    change _=Real.log ‖(p j).2 i‖-_;ring
  have ann(j):∀i,Real.exp (-M)≤‖z j i‖ ∧ ‖z j i‖≤Real.exp M:=by
    intro i
    have P:0<‖z j i‖:=norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) ((pw j).2.1 i))
    have B:|Real.log ‖z j i‖|≤M:=by rw [realz];exact (norm_le_pi_norm (logvec (p j).2-rayTime j • u) i).trans (bd j)
    exact ⟨(Real.le_log_iff_exp_le P).mp (abs_le.mp B).1,(Real.log_le_iff_le_exp P).mp (abs_le.mp B).2⟩
  obtain ⟨y,annY,φ,mono,lim⟩:=(compact_log_annulus (n:=n) M).tendsto_subseq ann
  have tor:Torus y:=fun i=>norm_ne_zero_iff.mp (ne_of_gt ((Real.exp_pos _).trans_le (annY i).1))
  refine ⟨(0,y),rfl,tor,?_⟩
  obtain ⟨a,an,co,_⟩:=face_limit V c nz u
  let C (j:ℕ):=a j • scaledRecord V c (faceDir u j)
  have inside(j:ℕ):Fin.cons 1 (z j)∈HSupport V (C j):=by
    dsimp only [C];rw [heval_smul_support _ _ _ (an j)]
    have eq:diagV (faceDir u j) (Fin.cons 1 (p j).2)=Fin.cons 1 (z j):=by
      funext i;refine Fin.cases ?_ (fun k=>?_) i
      · simp [diagV,face_dir_zero]
      · simp [diagV,z,face_dir_succ]
    exact eq ▸ (scaled_support V c _ (fun _=>Complex.exp_ne_zero _) _).mpr (pw j).2.2
  have lifted:Tendsto (fun j=>Fin.cons (1:ℂ) (z (φ j))) atTop (𝓝 (Fin.cons 1 y:Vec (n+1))):=by
    apply tendsto_pi_nhds.mpr;intro i;refine Fin.cases ?_ (fun k=>?_) i
    · simpa only [Fin.cons_zero] using (tendsto_const_nhds (x:=(1:ℂ)) (f:=atTop (α:=ℕ)))
    · simpa only [Fin.cons_succ,Function.comp_apply] using tendsto_pi_nhds.mp lim k
  exact projective_upper V C _ (fun j=>HSupport V (C j)) co (fun _=>Subset.rfl) mono.tendsto_atTop (fun j=>inside (φ j)) (fun h=>one_ne_zero (congrFun h 0)) lifted
end EAC.ResultI.Phase15
end

