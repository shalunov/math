import PowerDilation1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P V : M.obj}

theorem Exponent.dilation_gap (e : Exponent M Q R T U p f P) (u : MaxFIP M X V)
    (bad : BoundaryFailure M R f P X V) : DilationGap M U p := by
  obtain ⟨L,H,x,y,m,n,hx,hy,lh,hh,i,j,lt,high,low⟩ := bad
  obtain ⟨A,ma,ea⟩ := post m e.map
  obtain ⟨B,mb,eb⟩ := post n e.map
  rcases e.limit_or_gap u m lh hx ea with ha|gap
  · rcases e.limit_or_gap u n hh hy eb with hb|gap
    · obtain ⟨t,c,k,s,d⟩ := factor_between lt
      have a := ha.inflate e.fractions e.line u ma (e.map.2 _ hx).1 k
      have b := hb.inflate e.fractions e.line u mb (e.map.2 _ hy).1 k
      obtain ⟨Y,z,o,r,w⟩ := (low.both (a.both b u) u).hit u
      rw [ea _ z] at r
      rw [eb _ z] at w
      have l := (m.2 _ z).1
      have q := (n.2 _ z).1
      have v := r.plus w e.add (e.map.2 _ l).1 (e.map.2 _ q).1 (e.map.2 _ hx).1 (e.map.2 _ hy).1
      have v1 := e.sum_mem l q
      have v2 := e.sum_mem hx hy
      exact (high (((e.line _).mp (e.add.closed v2 v2)).upper _ _ d.1
        ((v.plus v e.add v1 v1 v2 v2) _ _ s o))).elim
    · exact gap
  · exact gap

variable (G D E : GroupCode M) {a σ τ θ W d b j t l : M.obj}

theorem midpoint_or_dilation (o : Exponent M Q R T U p f P) (h : MidpointLaw G d f P σ a)
    (ha : M.mem a R)
    (q : PowerAlgebra G D W) (s : PointScalars D R σ τ W)
    (u : MaxFIP M W V) (v : LimitGraph M R W V D.carrier d b)
    (k : Separation D E t j) (w : PushAction D E R τ θ j)
    (z : ∀ x, M.mem x D.carrier → M.app l (M.app j x) = M.app b x) :
    MidpointLaw E l f P θ a ∨ DilationGap M U p :=
  (power_quotient_midpoints G D E o h ha q s u v k w z).imp_right (o.dilation_gap u)

end IU1796.History
