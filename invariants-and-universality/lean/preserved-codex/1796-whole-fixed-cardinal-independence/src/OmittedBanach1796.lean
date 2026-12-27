import BanachPattern1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {T U P W B n q r b D i : M.obj} {s : ScalarSystem M} {o : Curve s} {c : AxisField s}

variable {Z t Y : M.obj}

/-- The obstruction uses the same signed field, exponent and half-scalar
    as the alleged list. Even after completion its *additive group*
    has no topological embedding into any member of Z. -/
theorem omitted_real (cp : M.CountablePower M.K) (sc : M.AtMost c.S M.K)
    (ht : M.mem t c.S) (e : joinVal M c.f t t = positiveCode (1 : MagnitudeCut s))
    (o : Curve s) (neg : MissesPatterns M Z) :
    ∃ E : GroupCode M, ∃ θ d, EligibleReal s c.S c.A c.f c.m o.P t E θ d ∧
      ∀ V, NormTopology E d V → ¬ ReceivesOne Z E V := by
  obtain ⟨T,U,r,u,avoids⟩ := neg
  obtain ⟨P,p⟩ := M.cartesian M.K M.omega
  obtain ⟨W,w⟩ := M.cartesian M.omega P
  have l : Blocks M T U P W := ⟨r,u,p,w⟩
  have b' := M.laws.K_spec.1
  have b := omega_le b'
  have sw := prod_size b' w b (prod_size b' p (M.refl_bound _) b)
  obtain ⟨B,m⟩ := unmarked_sets l
  obtain ⟨G,τ,d,h⟩ := internal_rows c o W B
  obtain ⟨X,z,g⟩ := local_at G h.normed.norm h.normed.abelian h.normed.definite
  have pat := banach_pattern l m h sw (row_size h.rows cp sw sc) g
  obtain ⟨E,θ,y,i,hE,k⟩ := h.complete cp sw sc ht e
  obtain ⟨V,b,v,_⟩ := norm_additive E cp hE
  have emb := ((linear_subspace_iff G E g v).mp (k.subspace G E)).1
  refine ⟨E,θ,y,hE,?_⟩
  intro V' top
  rw [norm_unique E top (v.opens E)]
  exact avoids E V (pat.lift r emb)

theorem lower_linear (cp : M.CountablePower M.K) (sc : M.AtMost c.S M.K)
    (ht : M.mem t c.S) (e : joinVal M c.f t t = positiveCode (1 : MagnitudeCut s))
    (o : Curve s) (neg : Omits M)
    (red : LinearReduction s c.S c.A c.f c.m o.P t)
    (l : LinearList s c.S c.A c.f c.m o.P t Y) : M.AtMost (M.power M.K) Y := by
  obtain ⟨Z,b,f,k⟩ := red _ l
  rcases neg _ f with m|no
  · exact ZFCModel.trans m b
  obtain ⟨E,θ,d,n,j⟩ := omitted_real (c := c) cp sc ht e o no
  obtain ⟨V,h,_,r⟩ := k _ _ _ n
  exact (j _ h r).elim

end IU1796.Lower
