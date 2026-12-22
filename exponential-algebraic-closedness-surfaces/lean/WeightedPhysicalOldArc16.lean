module
public import WeightedTrueResidualJets16
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
open Count.HP.Path.Relative
open MvPolynomial
variable {n k:ℕ}{K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
/-- Build the analytic old-ring place from the raw curve, rather than extending a
meromorphic function-field point. The old incidence may already have been cut down
to an arbitrary nongeneric clock slice. -/
theorem arc_of_incidence (hq:Generic V q)(closed:ClosedG V)(A:Rows k n)(clock:ℂ)
    (z:ℂ→Slots n k→ℂ)(an:∀i,AnalyticAt ℂ (fun s=>z s i) 0)
    (inc:∀ᶠs in 𝓝 (0:ℂ),∀P:MvPolynomial (Slots n k) ℂ,
      (∀p∈V,MvPolynomial.eval (signals p∘labels A) P=0)→MvPolynomial.eval (z s) P=0)
    (logs:∀j,∀ᶠs in 𝓝 (0:ℂ),z s (.inl (.inr j))*Complex.exp (-(z s (.inr (.inl (A j)))))=
      z 0 (.inl (.inr j))*Complex.exp (-(z 0 (.inr (.inl (A j)))))):
    ∃p:OldArc (addRead q A) (mulRead q A),p.clock=clock ∧∀ᶠs in 𝓝 (0:ℂ),∀i,p.η s (oldSlot q A i)=z s i:=by
  classical
  have has:∀ᶠs in 𝓝 (0:ℂ),∃f:OldRing q A→ₐ[ℂ]ℂ,∀i,f (oldSlot q A i)=z s i:=by
    filter_upwards [inc] with s h;apply old_place closed hq A;intro p hp;rw [aeval_eq_eval];exact h p hp
  obtain ⟨η0,zero⟩:=has.self_of_nhds
  let good (s:ℂ):Prop:=∃f:OldRing q A→ₐ[ℂ]ℂ,∀i,f (oldSlot q A i)=z s i
  letI dd (s:ℂ):Decidable (good s):=Classical.propDecidable _
  let η(s:ℂ):OldRing q A→ₐ[ℂ]ℂ:=if h:good s then h.choose else η0
  have eta:∀ᶠs in 𝓝 (0:ℂ),∀i,η s (oldSlot q A i)=z s i:=has.mono fun s h=>by
    have h' : good s := h
    simp only [η, dite_eq_ite, h', if_true] <;> first | exact h.choose_spec | simp only [dite_eq_left h']; exact h'.choose_spec
  have sur:Function.Surjective (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)):=by rw [←AlgHom.range_eq_top,←Algebra.adjoin_range_eq_range_aeval,oldSlot_generates]
  have hol(r:OldRing q A):AnalyticAt ℂ (fun s=>η s r) 0:=by
    obtain ⟨P,rfl⟩:=sur r;apply (analytic_eval_family an P).congr
    filter_upwards [eta] with s h
    rw [comp_aeval_apply,aeval_eq_eval];exact congrArg (fun f=>MvPolynomial.eval f P) (funext h).symm
  refine ⟨⟨η,hol,clock,?_⟩,rfl,eta⟩
  intro j;apply arc_log
  filter_upwards [eta,logs j] with s hs he
  simpa only [addRead,mulRead,eta.self_of_nhds,hs] using he

theorem arc_of_lifts (hq:Generic V q)(closed:ClosedG V)(A:Rows k n)(clock:ℂ)
    (z:ℂ→Slots n k→ℂ)(an:∀i,AnalyticAt ℂ (fun s=>z s i) 0)
    (lifts:∀ᶠs in 𝓝 (0:ℂ),∃p∈V,signals p∘labels A=z s)
    (logs:∀j,∀ᶠs in 𝓝 (0:ℂ),z s (.inl (.inr j))*Complex.exp (-(z s (.inr (.inl (A j)))))=
      z 0 (.inl (.inr j))*Complex.exp (-(z 0 (.inr (.inl (A j)))))):
    ∃p:OldArc (addRead q A) (mulRead q A),p.clock=clock ∧∀ᶠs in 𝓝 (0:ℂ),∀i,p.η s (oldSlot q A i)=z s i:=by
  apply arc_of_incidence hq closed A clock z an _ logs
  filter_upwards [lifts] with s hs P h;obtain ⟨p,mem,eq⟩:=hs;rw [←eq];exact h p mem
end EAC.ResultI.Weighted15.Leaf16.Spread
end
