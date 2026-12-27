import RowSize1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {o : Curve s} {c : AxisField s} {x y z W B F A d : M.obj}
variable {a b : MagnitudeCut s} {v u r : Vec s W}
variable {G : GroupCode M} {τ t : M.obj}

theorem AxisField.half_positive (ht : M.mem t c.S)
    (e : joinVal M c.f t t = positiveCode (1 : MagnitudeCut s)) :
    ∃ b, M.mem b s.R ∧ t = M.ordered M.empty b := by
  obtain ⟨u,v,p⟩ := parts_of s c.line.signed ht
  have q := c.line.add.2 _ _ _ _ _ _ p.rep p.rep
  rw [e] at q
  have r := q.cross (positive_rep 1)
  rcases p with ⟨m,_⟩|⟨_,rfl,_⟩
  · exact ⟨_,u.valid,m⟩
  have k := val_left (1 : MagnitudeCut s) (v+v)
  rw [Lean.Grind.Semiring.add_comm 1,← r,Lean.Grind.Semiring.add_zero,
    Lean.Grind.Semiring.add_zero] at k
  exact (val_nonzero s (val_unique k (val_zero _))).elim

/-- Apply the same sequential ultra-power construction in a model
    with countable power at K. In particular GCH is unnecessary. -/
theorem extension_completion (cp : M.CountablePower M.K) (small : M.AtMost G.carrier M.K)
    (h : RealNormed G s c.S c.A c.f c.m τ d) {a} (ha : M.mem a s.R)
    (test : MidpointLaw G d s.f o.P τ (M.ordered M.empty a)) :
    ∃ E : GroupCode M, ∃ θ e i, EligibleReal s c.S c.A c.f c.m o.P (M.ordered M.empty a) E θ e ∧
      LinearCopy G E c.S τ θ d e i := by
  obtain ⟨σ,n,w⟩ := c.line.recover G c.abs h
  have raw : MidpointLaw G d s.f o.P σ a := by
    intro x y hx hy
    have q := test _ _ hx hy
    unfold MidpointTest at q
    rw [w.pos _ _ ha (product_mem G hx hy),w.pos _ _ ha (product_mem G hx (inverse_mem G hy))] at q
    exact q
  obtain ⟨U,u⟩ := free_omega M
  obtain ⟨D,p,f,full⟩ := all_bounded G (n.bounds G) u.ultra
  obtain ⟨E,b,r,j,_,ρ,e,l,_,_,v,t',k,g,m,z,laws⟩ :=
    preserving_power G D n u.ultra p f (fun _ hx => ((full _).mp hx).2)
  have low := laws _ _ _ _ a o.exponent ha raw
  have card := ZFCModel.trans (sub_bound v.reps.sub) (sequence_mono cp small p.map)
  obtain ⟨x,hx⟩ := cut_distance G h.norm
  obtain ⟨y,hy⟩ := cut_distance E m.norm
  have step : SequentialPower G D E s.Q s.R s.f d U b x r j e y :=
    ⟨h.norm,hx,u,p,full,l,v,m.norm,g,hy⟩
  obtain ⟨i,hi⟩ := step.embedding G D E n.action t' k h.definite
  obtain ⟨θ,act⟩ := signed_action E c.line.signed m.action
  refine ⟨E,θ,e,i,⟨⟨m.abelian,m.norm,z,act.action,c.line.module_laws E m act,
    act.absolute E c.line.signed c.abs m.action m.norm m.homogeneous⟩,
    step.complete G D E m.abelian,density_of_size E m.norm card,?_⟩,
    hi.signed G E c.line.signed w act n.action⟩
  intro a' b' h₁ h₂
  unfold MidpointTest
  rw [act.pos _ _ ha (product_mem E h₁ h₂),act.pos _ _ ha (product_mem E h₁ (inverse_mem E h₂))]
  exact low _ _ h₁ h₂

theorem InternalRows.complete (j : InternalRows c o W B G τ d) (cp : M.CountablePower M.K)
    (sw : M.AtMost W M.K) (sc : M.AtMost c.S M.K) (ht : M.mem t c.S)
    (e : joinVal M c.f t t = positiveCode (1 : MagnitudeCut s)) :
    ∃ E : GroupCode M, ∃ θ e i, EligibleReal s c.S c.A c.f c.m o.P t E θ e ∧
      LinearCopy G E c.S τ θ d e i := by
  obtain ⟨a,ha,rfl⟩ := AxisField.half_positive (c := c) ht e
  exact extension_completion (o := o) (c := c) cp (row_size j.rows cp sw sc) j.normed ha
    (row_midpoint j.rows j.algebra j.scalars ht e)

end IU1796.Lower
