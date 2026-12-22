module
public import WeightedHankelRank16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn Set Metric Real Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem hankel_finset (S:Finset ℂ)(d:ℂ→ℂ)(non:∀u∈S,d u≠0):
    (hankel (fun k=>∑u∈S,d u*u^k) S.card).det≠0 ∧
    ∀k,S.card<k→(hankel (fun j=>∑u∈S,d u*u^j) k).det=0:=by
  let e:Fin S.card ≃ S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x:=fun j:Fin S.card=>(e j).val
  let a:=fun j:Fin S.card=>d (x j)
  have eq(k): (∑j:Fin S.card,a j*x j^k)=∑u∈S,d u*u^k:=
    (e.sum_comp (fun u:S=>d u*u.val^k)).trans (Finset.sum_coe_sort S (fun u:ℂ=>d u*u^k))
  have hi:=hankel_exact x a (Subtype.val_injective.comp e.injective) (fun j=>non _ (e j).2)
  simp_rw [eq] at hi
  refine ⟨hi,fun k big=>?_⟩
  have ho:=hankel_over x a big;simp_rw [eq] at ho;exact ho
theorem bank_card_le_degree {F:ℂ × ℂ → ℂ}{c b:ℂ}{R:ℝ}
    (an:AnalyticOnNhd ℂ (fun z=>F (b,z)) (closedBall c R)):
    (bank (fun z=>F (b,z)) c R).card ≤ (zeroPolynomial F c R b).natDegree:=by
  rw [zeroPolynomial,Polynomial.natDegree_prod _ _ (fun u _=>((Polynomial.monic_X_sub_C u).pow _).ne_zero)]
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  let S:=bank (fun z=>F (b,z)) c R
  rw [show S.card=(∑_u∈S,(1:ℕ)) by simp]
  apply Finset.sum_le_sum;intro u hu
  have nz:orderAt (fun z=>F (b,z)) c R u≠0:=(Set.Finite.mem_toFinset _).mp hu
  have nn:0≤orderAt (fun z=>F (b,z)) c R u:=an.divisor_nonneg u
  omega
def discriminating (F:ℂ × ℂ → ℂ)(c:ℂ)(R:ℝ)(k:ℕ)(b:ℂ):ℂ:=
  (hankel (fun a=>moment F c R (fun z=>z^a) b) k).det
theorem punctured_rank {F:ℂ × ℂ → ℂ}{c:ℂ}{r R:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀b∈U,∀z∈closedBall c R,z∉ball c r→F (b,z)≠0){b:ℂ}(hb:b∈U):
    ∃m:ℕ,∀ᶠw in 𝓝[≠] b,(bank (fun z=>F (w,z)) c R).card=m:=by
  let S:=fun w=>bank (fun z=>F (w,z)) c R
  let p:=discriminating F c R
  have h(k):AnalyticAt ℂ (p k) b:=by
    unfold p discriminating; simp only [Matrix.det_apply,hankel]
    apply Finset.analyticAt_fun_sum;intro σ _
    apply AnalyticAt.const_smul
    apply Finset.analyticAt_fun_prod;intro i _
    exact analytic_moment op rp lt an gap (fun z _=>analyticAt_id.pow _) b hb
  let flag:=fun k=>∀ᶠw in 𝓝[≠] b,p k w=0
  have stable(k):∀ᶠw in 𝓝[≠] b,p k w=0 ↔ flag k:=by
    rcases (h k).eventually_eq_zero_or_eventually_ne_zero with yes|no
    · have y:=yes.filter_mono (nhdsWithin_le_nhds (s:={b}ᶜ));exact y.mono (fun _ eq=>iff_of_true eq y)
    · have n:¬flag k:=fun t=>(no.and t).exists.elim (fun _ y=>y.1 y.2)
      exact no.mono (fun _ v=>iff_of_false v n)
  let N:=(zeroPolynomial F c R b).natDegree
  have late:∀ᶠw in 𝓝[≠] b, w∈U ∧ (S w).card≤N ∧ ∀k∈Finset.range (N+1),p k w=0 ↔flag k:=by
    filter_upwards [nhdsWithin_le_nhds (op.mem_nhds hb),(degree_local op rp lt an gap hb).filter_mono nhdsWithin_le_nhds,(eventually_all_finset _).mpr (fun k _=>stable k)] with w hw deg s
    refine ⟨hw,?_,s⟩
    exact (bank_card_le_degree (F:=F) (b:=w) (fun z hz=>(an _ ⟨hw,hz⟩).comp (analyticAt_const.prod analyticAt_id))).trans deg.le
  have tests(w):(p (S w).card w≠0) ∧ ∀k,(S w).card<k→p k w=0:=by
    apply hankel_finset;intro u hu
    exact_mod_cast (show orderAt (fun z=>F (w,z)) c R u≠0 from (Set.Finite.mem_toFinset _).mp hu)
  obtain ⟨w0,h0⟩:=late.exists
  refine ⟨(S w0).card,late.mono fun w hw=>?_⟩
  rcases lt_trichotomy (S w).card (S w0).card with small|same|large
  · have m:=(Finset.mem_range.mpr (Nat.lt_succ_of_le h0.2.1))
    exact False.elim ((tests w0).1 ((h0.2.2 _ m).mpr ((hw.2.2 _ m).mp ((tests w).2 _ small))))
  · exact same
  · have m:=(Finset.mem_range.mpr (Nat.lt_succ_of_le hw.2.1))
    exact False.elim ((tests w).1 ((hw.2.2 _ m).mpr ((h0.2.2 _ m).mp ((tests w0).2 _ large))))
end EAC.ResultI.Weighted15.Divisor16
end
