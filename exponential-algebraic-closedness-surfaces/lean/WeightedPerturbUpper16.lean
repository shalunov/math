module
public import WeightedGenericPerturb16
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem perturb_upper {g:ℂ→ℂ}{z:ℂ}(an:AnalyticAt ℂ g z)(zero:g z=0):
    ∃U:Set ℂ,U∈𝓝 z ∧ ∀(s:ℂ),s≠0→∀T:Finset ℂ,(∀t∈T,t∈U∧g t=s)→T.card≤(analyticOrderAt g z).toNat:=by
  by_cases ident:analyticOrderAt g z=⊤
  · let U:={t|g t=0}
    refine ⟨U,analyticOrderAt_eq_top.mp ident,?_⟩
    intro s sn T all
    have emp:T=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun t mem=>sn ((all t mem).2.symm.trans (all t mem).1))
    simp [emp]
  obtain ⟨n,eq⟩:=ENat.ne_top_iff_exists.mp ident
  have pos:0<n:=by
    by_contra! nn
    obtain rfl:n=0:=by omega
    exact an.analyticOrderAt_eq_zero.mp (by simpa using eq.symm) zero
  obtain ⟨a,h,az,ah,hz,dh,form⟩:=local_monomial an pos eq.symm
  let inv:=ah.hasStrictDerivAt.localInverse h _ z (dh.trans_ne one_ne_zero)
  let U:={t|inv (h t)=t ∧ g t=a*(h t)^n}
  have um:U∈𝓝 z:=(ah.hasStrictDerivAt.eventually_left_inverse (dh.trans_ne one_ne_zero)).and form
  refine ⟨U,um,?_⟩;intro s sn T all
  let J:=nthRootsFinset n (s/a)
  have maps:∀t∈T,h t∈J:=by
    intro t tm
    rw [mem_nthRootsFinset pos,eq_div_iff az]
    exact (mul_comm ..).trans ((all t tm).1.2.symm.trans (all t tm).2)
  have inject:Set.InjOn h T:=by intro x xm y ym ex;exact (all x xm).1.1.symm.trans ((congrArg inv ex).trans (all y ym).1.1)
  have small:J.card≤n:=by
    rw [show J=(nthRoots n (s/a)).toFinset from nthRootsFinset_def ..]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots ..)
  rw [←eq,ENat.toNat_coe]
  exact (Finset.card_image_of_injOn inject).ge.trans (by
    exact (Finset.card_le_card (Finset.image_subset_iff.mpr maps)).trans small)
end EAC.ResultI.Weighted15.Divisor16
end
