module
public import WeightedRegularPlaces16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
theorem displays_of_generation (g:S→+*K)(inj:Function.Injective g)
    (gen:∀F:Subfield K,(∀s:S,g s∈F)→∀a:K,a∈F)(a:K):Nonempty (Display g a):=by
  classical
  let F:Subfield K:={carrier:={v|Nonempty (Display g v)}
                     zero_mem':=by exact map_zero g ▸ ⟨Display.reg g 0⟩
                     one_mem':=by exact map_one g ▸ ⟨Display.reg g 1⟩
                     add_mem':=by rintro a b ⟨p⟩ ⟨q⟩;exact ⟨p.add q⟩
                     mul_mem':=by rintro a b ⟨p⟩ ⟨q⟩;exact ⟨p.mul q⟩
                     neg_mem':=by rintro a ⟨p⟩;exact ⟨p.neg⟩
                     inv_mem':=by rintro a ⟨p⟩;by_cases hz:a=0
                                  · rw [hz,inv_zero];exact map_zero g ▸ ⟨Display.reg g 0⟩
                                  · exact ⟨p.inv inj hz⟩}
  exact gen F (fun s=>⟨Display.reg g s⟩) a

variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R](B:DifferentialLeaf R)
theorem old_generated (G:Subfield B.L)(h:∀s,embedOld B s∈G)(a:B.L):a∈G:=by
  obtain ⟨p⟩:=old_display B a
  have nz:(embedOld B) p.den≠0:=by simpa using (embedOld_inj B).ne p.den_ne
  have e:=((div_eq_iff nz).mpr p.eq)
  rw [←e];exact G.div_mem (h _) (h _)

theorem clock_generated (G:Subfield (T B.L))(h:∀s:R[X],embedTime B s∈G)(a:T B.L):a∈G:=by
  have base (c:B.L):inc (C c)∈G:=by
    apply old_generated B (G.comap (emb B.L))
    intro s;change inc (C (embedOld B s))∈G
    have hh:=h (C s);change inc ((C s:R[X]).map _)∈G at hh;rw [Polynomial.map_C] at hh;exact hh
  have xid:inc (X:B.L[X])∈G:=by have hh:=h (X:R[X]);change inc ((X:R[X]).map _)∈G at hh;simpa only [Polynomial.map_X] using hh
  have incp(p:B.L[X]):inc p∈G:=by
    induction p using Polynomial.induction_on' with
    | add u v hu hv=>change (algebraMap B.L[X] _) (u+v)∈G;rw [map_add];exact G.add_mem hu hv
    | monomial n c=>rw [←C_mul_X_pow_eq_monomial];change (algebraMap B.L[X] _) (_*_)∈G;rw [map_mul,map_pow];exact G.mul_mem (base c) (G.pow_mem xid n)
  obtain ⟨p,q,nz,eq⟩:=IsFractionRing.div_surjective B.L[X] a
  rw [←eq];exact G.div_mem (incp p) (incp q)

def displayTime (a:T B.L):Display (embedTime B) a:=Classical.choice (displays_of_generation _ (embedTime_inj B) (clock_generated B) a)
end EAC.ResultI.Weighted15.Leaf16.Spread
end
