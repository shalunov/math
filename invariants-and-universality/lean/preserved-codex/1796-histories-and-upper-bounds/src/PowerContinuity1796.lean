import RootScaling1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P V L H x : M.obj}

/-- A single dilation works across all bases and all bracketing pairs.
    Replace an oversized upper exponent by one fixed upper bound for p.
    The model's numerator of that bound dominates the adjusted exponents. -/
theorem Exponent.no_gap (o : Exponent M Q R T U p f P) : ¬DilationGap M U p := by
  rintro ⟨i,j,k,gap⟩
  have e : Tables M Q T U := ⟨o.fractions,o.rows⟩
  have cut := (o.line _).mp o.cut
  obtain ⟨B,hB⟩ := cut.finite
  obtain ⟨l,w,k',m,s⟩ := factor_between k
  obtain ⟨t,d,lt,h,z⟩ := e.dilation B.numNat k'
  obtain ⟨a,b,c,r,v,hb,hc,u,y,n,q,no⟩ := gap t lt
  have cb : c.le B := (radius_le_total _ _).resolve_right
    (fun v' => hc (cut.upper _ _ v' hB))
  have low := e.root_dilate lt h z cb y q m n
  apply no
  rcases radius_le_total b B with p'|p'
  · exact ⟨b,c,w,hb,hc,e.root_dilate lt h z p' u q m n,low,s⟩
  · exact ⟨B,c,w,hB,hc,e.root_dilate lt h z (radius_self _) (e.shrink_bracket p' cb u y) q m n,low,s⟩

theorem Exponent.continuous (e : Exponent M Q R T U p f P) (u : MaxFIP M X V)
    (m : M.Map L X R) (h : CutLimit M V L x) (hx : M.mem x R)
    (val : ∀ i, M.mem i X → M.app H i = M.app P (M.app L i)) :
    CutLimit M V H (M.app P x) :=
  (e.limit_or_gap u m h hx val).resolve_right e.no_gap

theorem Exponent.no_failure (o : Exponent M Q R T U p f P) (u : MaxFIP M X V) :
    ¬BoundaryFailure M R f P X V := fun bad => o.no_gap (o.dilation_gap u bad)

variable (G D E : GroupCode M) {a σ τ θ W d b j t l : M.obj}

/-- The actual cut version of the p-law survives taking limit lengths
    and separating the zero-length classes, for all pairs in the quotient. -/
theorem limit_midpoints (o : Exponent M Q R T U p f P) (h : MidpointLaw G d f P σ a)
    (ha : M.mem a R)
    (q : PowerAlgebra G D W) (s : PointScalars D R σ τ W)
    (u : MaxFIP M W V) (v : LimitGraph M R W V D.carrier d b)
    (k : Separation D E t j) (w : PushAction D E R τ θ j)
    (z : ∀ x, M.mem x D.carrier → M.app l (M.app j x) = M.app b x) :
    MidpointLaw E l f P θ a :=
  (midpoint_or_dilation G D E o h ha q s u v k w z).resolve_right o.no_gap

end IU1796.History
