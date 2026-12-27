import AdditiveCode1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S A f m P a Y : M.obj}

def LinearList (s : ScalarSystem M) (S A f m P a Y : M.obj) :=
  (∀ y, M.mem y Y → ∃ H : GroupCode M, ∃ τ d, y = recordAt H τ d ∧
    EligibleReal s S A f m P a H τ d) ∧
  (∀ (G : GroupCode M) σ b, EligibleReal s S A f m P a G σ b →
    ∃ H : GroupCode M, ∃ τ d i, M.mem (recordAt H τ d) Y ∧ LinearSubspace G H S σ τ b d i)

theorem BanachList.linear (h : BanachList s S A f m P a Y) : LinearList s S A f m P a Y := by
  refine ⟨h.1,fun G σ d n => ?_⟩
  obtain ⟨H,τ,u,i,z,l⟩ := h.2 G σ d n
  exact ⟨H,τ,u,i,z,l.subspace G H⟩

theorem LinearList.host (h : LinearList s S A f m P a Y)
    {H : GroupCode M} {τ d} (j : M.mem (recordAt H τ d) Y) :
    EligibleReal s S A f m P a H τ d := by
  obtain ⟨J,θ,u,k,n⟩ := h.1 _ j
  obtain ⟨rfl,e⟩ := same_diagram H k
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact n

/-- The actual set of additive hosts obtained from any list of real
    subspace hosts. All names here are internal sets of M. -/
theorem additive_hosts (cp : M.CountablePower M.K) (h : LinearList s S A f m P a Y) :
    ∃ Z, M.AtMost Z Y ∧
      (∀ z, M.mem z Z → ∃ H : GroupCode M, ∃ t, z = diagram H t ∧ MetricClass M Abelian H t) ∧
      (∀ (G : GroupCode M) σ d, EligibleReal s S A f m P a G σ d →
        ∀ t, NormTopology G d t →
          ∃ H : GroupCode M, ∃ v i, M.mem (diagram H v) Z ∧ TopEmbedding G H t v i) := by
  obtain ⟨Z,b,k⟩ := count_image Y (M.env s.Q) (fun w => AdditiveCode M (w 2) (w 1) (w 0))
    (by apply dAdditive) (by apply dAdditive) (by
      intro y hy
      obtain ⟨G,σ,d,rfl,n⟩ := h.1 _ hy
      obtain ⟨t,_,p,_⟩ := norm_additive G cp n
      exact ⟨_,(additive_code G n.1.norm (p.opens G)).mpr rfl,
        fun _ a => (additive_code G n.1.norm (p.opens G)).mp a⟩)
  refine ⟨Z,b,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,u⟩ := (k _).mp hz
    obtain ⟨G,σ,d,rfl,n⟩ := h.1 _ hy
    obtain ⟨t,_,p,l⟩ := norm_additive G cp n
    exact ⟨G,t,(additive_code G n.1.norm (p.opens G)).mp u,l⟩
  intro G σ d n t v
  obtain ⟨H,τ,e,i,j,l⟩ := h.2 G σ d n
  have w := h.host j
  obtain ⟨r,_,p,_⟩ := norm_additive G cp n
  obtain ⟨u,_,q,_⟩ := norm_additive H cp w
  rw [norm_unique G v (p.opens G)]
  exact ⟨H,u,i,(k _).mpr ⟨_,j,(additive_code H w.1.norm (q.opens H)).mpr rfl⟩,
    ((linear_subspace_iff G H p q).mp l).1⟩

end IU1796.History
