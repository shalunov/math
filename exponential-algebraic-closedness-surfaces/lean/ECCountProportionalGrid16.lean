module
public import ECCountCharacterFibre16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}
theorem same_modulus_lift (p u:Vec d)(pt:Torus p)(ut:Torus u)(eq:logvec u=logvec p):
    ∃v:Vec d,‖v‖≤Real.pi ∧p*expo v=u:=by
  let v:=liftedLog p u
  have hn(i:Fin d):‖u i‖=‖p i‖:=Real.strictMonoOn_log.injOn (norm_pos_iff.mpr (ut i)) (norm_pos_iff.mpr (pt i)) (congrFun eq i)
  refine ⟨v,(pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun i=>?_ ),?_⟩
  · have zero:(v i).re=0:=by simp [v,liftedLog,Complex.log_re,norm_mul,norm_inv,hn i,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (pt i))]
    rw [←Complex.abs_im_eq_norm.mpr zero]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le,Complex.log_im_le_pi _⟩
  · funext i;change p i*Complex.exp (Complex.log ((p i)⁻¹*u i))=u i
    rw [Complex.exp_log (mul_ne_zero (inv_ne_zero (pt i)) (ut i)),←mul_assoc,mul_inv_cancel₀ (pt i),one_mul]

theorem large_grid (ε:ℝ)(ep:0<ε):∃D:ℕ,0<D ∧∀m:ℕ,D≤m→
    Real.pi+((m/D:ℕ):ℝ)*‖turn‖<ε*(m:ℝ):=by
  obtain ⟨D,hd⟩:=exists_nat_gt ((Real.pi+‖turn‖)/ε)
  have dp:0<D:=by
    have :0 < (D:ℝ):=lt_trans (div_pos (add_pos_of_pos_of_nonneg Real.pi_pos (norm_nonneg _)) ep) hd
    exact_mod_cast this
  refine ⟨D,dp,fun m hdm=>?_⟩
  have h1:Real.pi+‖turn‖<(D:ℝ)*ε:=(div_lt_iff₀ ep).mp hd
  have mp:0<(m:ℝ):=by exact_mod_cast (lt_of_lt_of_le dp hdm)
  have h2: ((m/D:ℕ):ℝ)*(D:ℝ)≤m:=by exact_mod_cast Nat.div_mul_le_self m D
  have leπ:=mul_le_mul_of_nonneg_left (show (D:ℝ)≤m by exact_mod_cast hdm) Real.pi_pos.le
  have leT:=mul_le_mul_of_nonneg_right h2 (norm_nonneg turn)
  have less:=mul_lt_mul_of_pos_right h1 mp
  by_contra! bad
  have bad' := mul_le_mul_of_nonneg_right bad (show 0≤(D:ℝ) by positivity)
  nlinarith only [bad',leπ,leT,less]

theorem many_on_every_modulus (N:Matrix (Fin d) (Fin n) ℝ)(S:Set (Vec n))(defin:PointTest S)(tor:∀y∈S,Torus y)
    (g:Vec d→Vec n)(t:Vec d)(an:AnalyticAt ℂ g t)(ht:Torus (g t))
    (wed:invariantForm (N.map (algebraMap ℝ ℂ)) (fun i z=>g z i) t axis≠0)(near:∀ᶠz in 𝓝 t,g z∈S):
    ∃D:ℕ,0<D ∧∀ᶠ M:Fin d→Vec n in 𝓝 (fun j i=>(N j i:ℂ)),
        ∀(m:ℕ),D≤m→∀B:Rows d n,scaledRows B m=M→∀r:Space d,∃u:Vec d,Torus u∧logvec u=r∧
          ∃e:(Fin d→Fin (m/D))↪Vec n,∀j,e j∈S∧monMap B (e j)=u:=by
  obtain ⟨ε,ep,all⟩:=uniform_branch_box N g t an ht wed S near
  obtain ⟨D,dp,small⟩:=large_grid ε ep
  refine ⟨D,dp,?_⟩
  filter_upwards [all] with M hh
  intro m hm B b
  let P(u:Vec d):Prop:=∃e:(Fin d→Fin (m/D))↪Vec n,∀j,e j∈S ∧monMap B (e j)=u
  have test:PlaceConstructible (BP d) (fun φ=>P (slot φ)):=test_lifts S defin tor B _
  have whole(u:Vec d)(ut:Torus u)(eq:logvec u=logvec (monMap B (g t))):P u:=by
    obtain ⟨v,bv,rfl⟩:=same_modulus_lift _ _ (mon_torus B ht) ut eq
    exact number_of_lifts B _ ht S (dp.trans_le hm) ε ep (b ▸ hh) v ((add_le_add bv (le_refl _)).trans_lt (small m hm))
  exact (modulus_transport P test _ whole).choose_spec.2.2
end EAC.ResultI.Phase15
end

