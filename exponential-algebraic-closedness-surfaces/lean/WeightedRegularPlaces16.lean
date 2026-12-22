module
public import WeightedSpatialFraction16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
variable {I:Type}(σ:I→S→+*E)
def goodFilter :Filter I where
  sets:={O|∃s:S,s≠0 ∧ ∀i,σ i s≠0→i∈O}
  univ_sets:=⟨1,one_ne_zero,fun _ _=>trivial⟩
  sets_of_superset:=by rintro U V ⟨s,ns,hu⟩ uv;exact ⟨s,ns,fun i hi=>uv (hu i hi)⟩
  inter_sets:=by
    rintro U V ⟨s,ns,hu⟩ ⟨t,nt,hv⟩
    refine ⟨s*t,mul_ne_zero ns nt,fun i hi=>?_⟩;rw [map_mul] at hi
    exact ⟨hu i (left_ne_zero_of_mul hi),hv i (right_ne_zero_of_mul hi)⟩
theorem cut_iff {O:I→Prop}:(∀ᶠi in goodFilter σ,O i)↔∃s:S,s≠0 ∧∀i,σ i s≠0→O i:=Iff.rfl
theorem regular_cut (s:S)(nz:s≠0):∀ᶠi in goodFilter σ,σ i s≠0:=⟨s,nz,fun _ h=>h⟩
variable {g:S→+*K}
theorem regular_read {a:K}(p:Display g a):∀ᶠi in goodFilter σ,p.good (σ i):=regular_cut σ p.den p.den_ne
theorem read_eq (inj:Function.Injective g){a:K}(p q:Display g a):
    ∀ᶠi in goodFilter σ,p.read (σ i)=q.read (σ i):=by
  filter_upwards [regular_read σ p,regular_read σ q] with i pp qq
  exact p.same inj q (σ i) pp qq
variable (P:∀a:K,Display g a)(inj:Function.Injective g)
def spec (i:I)(v:K):E:=(P v).read (σ i)
include inj
 theorem spec_ref {a:K}(Q:Display g a):∀ᶠi in goodFilter σ,spec σ P i a=Q.read (σ i):=read_eq σ inj (P a) Q
theorem spec_reg (s:S):∀ᶠi in goodFilter σ,spec σ P i (g s)=σ i s:=by
  simpa only [Display.reg,Display.read,map_one,div_one] using spec_ref σ P inj (Display.reg g s)
theorem spec_add (a b:K):∀ᶠi in goodFilter σ,spec σ P i (a+b)=spec σ P i a+spec σ P i b:=by
  filter_upwards [spec_ref σ P inj ((P a).add (P b)),regular_read σ (P a),regular_read σ (P b)] with i h ha hb
  exact h.trans (Display.read_add _ _ _ ha hb)
theorem spec_mul (a b:K):∀ᶠi in goodFilter σ,spec σ P i (a*b)=spec σ P i a*spec σ P i b:=by
  filter_upwards [spec_ref σ P inj ((P a).mul (P b))] with i h;exact h.trans (Display.read_mul ..)
theorem spec_neg (a:K):∀ᶠi in goodFilter σ,spec σ P i (-a)= -spec σ P i a:=by
  filter_upwards [spec_ref σ P inj ((P a).neg)] with i h;exact h.trans (Display.read_neg ..)
theorem spec_zero:∀ᶠi in goodFilter σ,spec σ P i 0=0:=by simpa only [map_zero] using spec_reg σ P inj 0
theorem spec_one:∀ᶠi in goodFilter σ,spec σ P i 1=1:=by simpa only [map_one] using spec_reg σ P inj 1
theorem spec_ne {a:K}(nz:a≠0):∀ᶠi in goodFilter σ,spec σ P i a≠0:=by
  have hn:(P a).num≠0:=by
    intro h;have e:=(P a).eq;rw [h,map_zero] at e
    have bad: g (P a).den=0:=(mul_eq_zero.mp e.symm).resolve_left nz
    exact (P a).den_ne (inj (bad.trans (map_zero g).symm))
  filter_upwards [regular_cut σ (P a).num hn,regular_read σ (P a)] with i n d
  exact div_ne_zero n d
theorem spec_inv (a:K):∀ᶠi in goodFilter σ,spec σ P i a⁻¹=(spec σ P i a)⁻¹:=by
  by_cases nz:a=0
  · subst a;filter_upwards [spec_zero σ P inj] with i hi;simp [hi]
  filter_upwards [spec_ref σ P inj ((P a).inv inj nz)] with i h
  exact h.trans (Display.read_inv ..)
end EAC.ResultI.Weighted15.Leaf16.Spread
end
