module
public import WeightedSpatialJetReadout16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
open Wronskian16
variable {I F:Type}[Field F][Algebra F K][Algebra ℂ E](σ:I→S→+*E){g:S→+*K}
    (P:∀a:K,Display g a)(inj:Function.Injective g)(δ:Derivation F K K)(D:I→Derivation ℂ E E)(speed:I→E)
    (correct:∀z,CorrectAt σ P δ D speed z)
/-- Ordinary-coordinate conversion entries already lie in the OLD rational clock
field, so the prior level bounds their inverses and derivatives through finite marks. -/
def convertJet (W:K):ℕ→ℕ→K
  | 0,j=>if j=0 then 1 else 0
  | n+1,j=>δ (convertJet W n j)+(if j=0 then 0 else δ W*convertJet W n (j-1))
include inj correct
theorem convert_readout (W:K)(n j:ℕ):∀ᶠi in goodFilter σ,D i (spec σ P i W)=1→
    speedT (D i) (spec σ P i (δ W)) n j=spec σ P i (convertJet δ W n j):=by
  induction n generalizing j with
  | zero=>
    by_cases h:j=0
    · filter_upwards [spec_one σ P inj] with i e _;simp only [speedT,convertJet,h,if_true,e]
    · filter_upwards [spec_zero σ P inj] with i e _;simp only [speedT,convertJet,h,if_false,e]
  | succ n ih=>
    let q:=convertJet δ W n j
    let k:=convertJet δ W n (j-1)
    let s:=if j=0 then 0 else δ W*k
    filter_upwards [ih j,ih (j-1),free_speed σ P inj δ D speed correct W,correct q,
      spec_add σ P inj (δ q) s,spec_mul σ P inj (δ W) k,spec_zero σ P inj] with i a b hf hq ha hm zero free
    obtain ⟨non,inv⟩:=hf free
    change spec σ P i (δ W)*D i (speedT (D i) (spec σ P i (δ W)) n j)+_=spec σ P i (δ q+s)
    rw [a free,hq,inv,←mul_assoc,inv_mul_cancel₀ non,one_mul,ha]
    congr 1
    by_cases jj:j=0
    · simp only [s,jj,if_true,zero]
    · have bk:=b free;rw [inv] at bk
      simp only [s,jj,if_false,hm,inv];rw [bk]

end EAC.ResultI.Weighted15.Leaf16.Spread
end
