module
public import WeightedScoreTail15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n d:ℕ}
theorem cycleCoeff_congr_on (S:Set (Vec n)) (π:Vec n→Vec d) (p q:Fin d→Normal14.BP n) {f h:Vec n→ℂ}
    (eq:EqOn f h S):cycleCoeff S π p q f=cycleCoeff S π p q h:=by
  unfold cycleCoeff;apply integral_congr_ae;apply ae_of_all;intro u;by_cases yes:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice yes
    rw [frameTrace_eq _ (coeffForm_local f p q) F,frameTrace_eq _ (coeffForm_local h p q) F]
    apply Finset.sum_congr rfl;intro j _
    have m:F.g j u∈S∩π ⁻¹' {u}:=F.good.self_of_nhds.2.2 ▸ mem_range_self j
    simp only [coeffForm,eq m.1]
  · simp [frameTrace,yes]
namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem inactive_term_limit {S:Set (Vec n)} (pr:ClosedPrime S) (sc:IsClosed S) (up:¬AtLeast S id (d+1)) (π:Vec n→Vec d)
    (P Q:Fin d→Normal14.BP n) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    (f:Vec n→ℂ) (fc:Continuous f) (fk:HasCompactSupport f)
    (off:∀x∈tsupport f,x∈S→pairGap A i j x+pairGap B k l x≠0):
    Tendsto (fun m=>cycleCoeff S π P Q (fun x=>f x*mixedWeight A B (width m) (width m) x i j k l)) atTop (𝓝 0):=by
  let K:=tsupport f∩S
  have kc:IsCompact K:=fk.inter_right sc
  let gap:=fun x=>pairGap A i j x+pairGap B k l x
  have cg:Continuous gap:=(pairGap_cont A i j).add (pairGap_cont B k l)
  obtain ⟨h,hp,small⟩:=kc.exists_forall_le' cg.continuousOn (fun x (hx:x∈K)=>lt_of_le_of_ne (add_nonneg (pairGap_nonneg ..) (pairGap_nonneg ..)) (Ne.symm (off x hx.1 hx.2)))
  obtain ⟨M,bm⟩:=fk.exists_bound_of_continuousOn fc.continuousOn
  let F:=max 0 M
  have fp:0≤F:=le_max_left ..
  obtain ⟨C,cn,bd⟩:=cycleCoeff_sup_bound S pr up π P Q K kc
  let D:=F*(6/h^3)*C
  have bound (m:ℕ):‖cycleCoeff S π P Q (fun x=>f x*mixedWeight A B (width m) (width m) x i j k l)‖≤width m*D:=by
    let ψ:=fun x=>S.indicator (fun x=>f x*mixedWeight A B (width m) (width m) x i j k l) x
    rw [cycleCoeff_congr_on S π P Q (h:=ψ) (fun x xs=>by simp [ψ,xs])]
    have n:0≤F*((6/h^3)*width m):=mul_nonneg fp (mul_nonneg (by positivity) (width_pos m).le)
    have weight (x):‖ψ x‖≤F*((6/h^3)*width m):=by
      by_cases hk:x∈K
      · simp only [ψ,indicator_of_mem hk.2,norm_mul];exact mul_le_mul ((bm x hk.1).trans (le_max_right ..))
          (mixed_score_tail A B i j k l hp (width_pos m) x (small x hk)) (norm_nonneg _) fp
      · by_cases hs:x∈S
        · have nx:x∉tsupport f:=fun hf=>hk ⟨hf,hs⟩
          simp [ψ,hs,image_eq_zero_of_notMem_tsupport nx,n]
        · simp [ψ,hs,n]
    have k (x) (no:x∉K):ψ x=0:=by
      by_cases hs:x∈S
      · simp [ψ,hs,image_eq_zero_of_notMem_tsupport (fun hf=>no ⟨hf,hs⟩ : x∉tsupport f)]
      · simp [ψ,hs]
    exact (bd ψ _ n weight k).trans_eq (by dsimp [D];ring)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds (by simpa using width_lim.mul_const D) (fun _=>norm_nonneg _) bound

/-- A dead edge-pair never contributes; every other surviving pair must
simultaneously tie for the maximum in BOTH true fans on the test support. -/
theorem wall_support_test {S:Set (Vec n)} (pr:ClosedPrime S) (sc:IsClosed S) {r:ℕ} (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (f:Vec n→ℂ) (fc:Continuous f) (fk:HasCompactSupport f)
    (alive:Pairs I J→Prop)
    (dead:∀i j k l,¬alive ((i,j),(k,l))→∀h:Vec n→ℂ,cycleCoeff S π (mixedBank A B p i j k l) (mixedBank A B q i j k l) h=0)
    (off:∀i j k l,alive ((i,j),(k,l))→∀x∈tsupport f,x∈S→pairGap A i j x+pairGap B k l x≠0):
    wallCurrent S π p q f A B=0:=by
  let H:=fun (i j:I) (k l:J) m=>cycleCoeff S π (mixedBank A B p i j k l) (mixedBank A B q i j k l)
    (fun x=>f x*mixedWeight A B (width m) (width m) x i j k l)
  have z i j k l:Tendsto (H i j k l) atTop (𝓝 0):=by
    by_cases ok:alive ((i,j),(k,l))
    · exact inactive_term_limit pr sc up π _ _ A B i j k l f fc fk (off i j k l ok)
    · exact (tendsto_const_nhds (x:=(0:ℂ))).congr (fun m=>(dead i j k l ok _).symm)
  have tz (k l j):Tendsto (fun m=>∑i,H j i k l m) atTop (𝓝 0):=by simpa using tendsto_finsetSum Finset.univ (fun i _=>z j i k l)
  have ty (k l):Tendsto (fun m=>∑j,∑i,H j i k l m) atTop (𝓝 0):=by simpa using tendsto_finsetSum Finset.univ (fun j _=>tz k l j)
  have tx (k):Tendsto (fun m=>∑l,∑j,∑i,H j i k l m) atTop (𝓝 0):=by simpa using tendsto_finsetSum Finset.univ (fun l _=>ty k l)
  have th:Tendsto (fun m=>∑k,∑l,∑j,∑i,H j i k l m) atTop (𝓝 0):=by simpa using tendsto_finsetSum Finset.univ (fun k _=>tx k)
  exact (th.congr (fun m=>(mixed_action S pr up π p q f fc fk A B (width_pos m) (width_pos m)).symm)).limUnder_eq
end Fan
end EAC.ResultI.Weighted15
end
