module
public import WeightedCotangentSpread16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Algebra Cardinal KaehlerDifferential
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path Count.HP.Path.Forms StrictCone
variable {K E:Type}[Field K][Algebra ℂ K][CharZero K][Field E][Algebra ℂ E]
theorem cotangent_rank : Module.rank K Ω[K⁄ℂ]≤trdeg ℂ K:=by
  obtain ⟨B,base⟩:=(geom K).exists_isBase
  let W:=Submodule.span K (KaehlerDifferential.D ℂ K '' B)
  have allx(x:K):KaehlerDifferential.D ℂ K x∈W:=by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    apply kill_algebraic (W.mkQ.compDer (KaehlerDifferential.D ℂ K)) B
    · intro u hu;exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨u,hu,rfl⟩)
    · rw [base.closure_eq];exact mem_univ _
  have top:W=⊤:=top_unique (by rw [←span_range_derivation ℂ K];exact Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩;exact allx x))
  have rk:Module.rank K W≤trdeg ℂ K:=(rank_span_le _).trans (mk_image_le.trans (AlgebraicIndependent.matroid_isBase_iff.mp base).cardinalMk_eq_trdeg.le)
  rw [top,rank_top] at rk;exact rk

def regularForm (x y:K):Ω[K⁄ℂ]:=KaehlerDifferential.D ℂ K y-y • KaehlerDifferential.D ℂ K x

theorem frame_total {k:ℕ} (G:Fin k→Ω[K⁄ℂ])(u:K)(li:LinearIndependent K (Fin.cons (KaehlerDifferential.D ℂ K u) G))
    (dg:trdeg ℂ K=(k+1:ℕ)):
    Submodule.span K (range (Fin.cons (KaehlerDifferential.D ℂ K u) G))=⊤:=by
  apply top_unique;intro z _;by_contra no
  have ind:=li.finCons no
  have bad:=ind.cardinal_le_rank.trans ((cotangent_rank (K:=K)).trans_eq dg)
  simp only [mk_fin,Nat.cast_add,Nat.cast_one] at bad
  exact (by omega:¬k+1+1≤k+1) (by exact_mod_cast bad)

theorem regular_frame_independent {k:ℕ} (φ:K→ₐ[ℂ]E)(x y:Fin k→K)(u:K)(nn:∀i,y i≠0)
    (li:LinearIndependent E (fun i=>omega (φ (x i)) (φ (y i))))
    (e:Derivation ℂ E E)(log:∀i,e (φ (y i))=φ (y i)*e (φ (x i)))(moving:e (φ u)≠0):
    LinearIndependent K (Fin.cons (KaehlerDifferential.D ℂ K u) (fun i=>regularForm (x i) (y i))):=by
  classical
  letI:Algebra K E:=φ.toRingHom.toAlgebra
  letI:IsScalarTower ℂ K E:=IsScalarTower.of_algebraMap_eq fun c=>(φ.commutes c).symm
  have ae(z:K):algebraMap K E z=φ z:=rfl
  let Ψ (d:Derivation ℂ E E):Ω[K⁄ℂ] →ₗ[K] E:=(d.compAlgebraMap K).liftKaehlerDifferential
  have read(d:Derivation ℂ E E)(z:K):Ψ d (KaehlerDifferential.D ℂ K z)=d (φ z):=Derivation.liftKaehlerDifferential_comp_D _ _
  have rf(d:Derivation ℂ E E)(i):Ψ d (regularForm (x i) (y i))=φ (y i)*omega (φ (x i)) (φ (y i)) d:=by
    rw [regularForm,map_sub,map_smul,read,read,omega,Algebra.smul_def,ae]
    change _=φ (y i)*(d (φ (y i))/φ (y i)-_)
    have h:=(_root_.map_ne_zero φ).mpr (nn i)
    field_simp <;> ring
  apply Fintype.linearIndependent_iff.mpr;intro c hc
  have zero(d:Derivation ℂ E E):φ (c 0)*d (φ u)+∑i,φ (c i.succ)*(φ (y i)*omega (φ (x i)) (φ (y i)) d)=0:=by
    have h:=congrArg (Ψ d) hc
    rw [map_sum,Fin.sum_univ_succ,map_zero] at h
    simpa only [Fin.cons_zero,Fin.cons_succ,map_smul,read,rf,Algebra.smul_def,ae] using h
  have c0:c 0=0:=by
    have kill(i):omega (φ (x i)) (φ (y i)) e=0:=by unfold omega;rw [log,mul_div_cancel_left₀ _ ((_root_.map_ne_zero φ).mpr (nn i)),sub_self]
    have eq:=zero e;simp only [kill,mul_zero,Finset.sum_const_zero,add_zero,mul_eq_zero,moving,or_false] at eq
    exact φ.injective (eq.trans (map_zero φ).symm)
  have eql:∑i,(φ (c i.succ)*φ (y i)) • omega (φ (x i)) (φ (y i))=0:=by
    funext d;simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,Pi.zero_apply,c0,map_zero,zero_mul,zero_add] using zero d
  intro i;refine Fin.cases c0 (fun j=>?_) i
  have hh:=Fintype.linearIndependent_iff.mp li _ eql j
  exact φ.injective (((mul_eq_zero.mp hh).resolve_right ((_root_.map_ne_zero φ).mpr (nn j))).trans (map_zero φ).symm)
end EAC.ResultI.Weighted15.Leaf16.Spread
end
