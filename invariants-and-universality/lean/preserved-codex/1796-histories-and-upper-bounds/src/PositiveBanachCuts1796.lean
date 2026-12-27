import CutMinkowski1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w P B T U p : M.obj}

theorem Exponent.triangle_pair (e : Exponent M Q R T U p f P) (c : Coefficients M Q R f g w)
    (m : RootGraph M R P B) : PairTriangle M R f B P := by
  intro x y u v hx hy hu hv
  let s : ScalarSystem M := ⟨Q,R,f,g,w,c⟩
  let o : Curve s := ⟨T,U,p,P,e⟩
  let a : MagnitudeCut s := ⟨x,hx⟩
  let b : MagnitudeCut s := ⟨y,hy⟩
  let d : MagnitudeCut s := ⟨u,hu⟩
  let r : MagnitudeCut s := ⟨v,hv⟩
  let len (i j : MagnitudeCut s) : MagnitudeCut s :=
    ⟨PairLength M f B P i.obj j.obj,(m.1.2 _ (e.sum_mem i.valid j.valid)).1⟩
  have law (i j : MagnitudeCut s) : o.atCut (len i j) = o.atCut i + o.atCut j :=
    MagnitudeCut.unique (m.2.1 _ (e.sum_mem i.valid j.valid)).1
  have h := o.minkowski (law a b) (law d r)
  exact e.reflects_order (len (a+d) (b+r)).valid (len a b + len d r).valid
    (show o.atCut (len (a+d) (b+r)) ≤ o.atCut (len a b + len d r) by rw [law]; exact h)

/-- Positive internal Banach construction on the actual signed cut
    presentation. The host is selected before all eligible guests. -/
theorem positive_banach_cuts (M : ZFCModel.{0}) (gch : M.GCH) :
    ∃ Q R S A f g w half two T U, Fractions M Q ∧ Coefficients M Q R f g w ∧
      SignedLine M Q R S ∧ Magnitude M S R A ∧ Below M R ∧ Below M S ∧
      M.mem half R ∧ (∀ r, M.mem (frac r) half ↔ Strict (reciprocal (twoRadius M)) r) ∧
      M.mem two R ∧ (∀ r, M.mem (frac r) two ↔ Strict (twoRadius M) r) ∧
      RowPowers M Q T U ∧
      ∀ p, M.mem p R → M.sub p two → p ≠ two →
      ∃ P B, Exponent M Q R T U p f P ∧ RootGraph M R P B ∧
        UniversalCuts M Q R S A f g w P half := by
  obtain ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,b,k,j,h,v,y,r,u,all⟩ :=
    positive_signed_stage M gch
  refine ⟨Q,R,S,A,f,g,w,half,two,T,U,q,c,s,b,k,j,h,v,y,r,u,?_⟩
  intro p hp l ne
  obtain ⟨P,B,o,d,_,recv⟩ := all p hp l ne
  exact ⟨P,B,o,d,recv (o.triangle_pair c d)⟩

end IU1796.History
