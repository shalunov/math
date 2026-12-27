import PowerContinuity1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R d σ w f g W V τ θ e : M.obj} (G D E : GroupCode M)

/-- The source, target and scalar actions are fixed before the exponent. -/
def PreservesLaws (Q R d σ f e θ : M.obj) :=
  ∀ T U p P a, Exponent M Q R T U p f P → M.mem a R →
    MidpointLaw G d f P σ a → MidpointLaw E e f P θ a

theorem preserving_power (h : NormSpace G Q R f g w σ d)
    (ultra : MaxFIP M W V) (power : PowerAlgebra G D W)
    (stable : StableScalars M R σ W D.carrier)
    (bound : ∀ x, M.mem x D.carrier → BoundedRow M V d x) :
    ∃ E : GroupCode M, ∃ b r j τ θ e,
      LimitGraph M R W V D.carrier d b ∧ CutNorm D Q R f b ∧ NormDistance D b r ∧
      Separation D E r j ∧ PointScalars D R σ τ W ∧ PushAction D E R τ θ j ∧
      (∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app b x) ∧
      NormSpace E Q R f g w θ e ∧ Definite E Q e ∧ PreservesLaws G E Q R d σ f e θ := by
  have a := h.bounds G
  have ab := power.abelian G D h.abelian
  obtain ⟨b,l⟩ := limit_graph a.add.1 a.line ultra a.norm power.map bound
  have n := limit_norm G D power ultra l h.norm
  obtain ⟨r,v⟩ := cut_distance D n
  obtain ⟨E,j,c⟩ := separated_group D (v.pre D n ab)
  obtain ⟨e,y,z,s⟩ := quotient_length D E n v ab c
  obtain ⟨τ,t⟩ := scalar_graph G D power h.action stable
  have k := t.laws G D power h.coeff h.laws
  have i := scale_bound G D power t ultra l a
  obtain ⟨θ,o⟩ := push_action D E i n v t.1 (k.respects D t.1) a.times c
  have eq := o.scale D E t.1 (limit_scale G D power t ultra l a n k) c s
  exact ⟨E,b,r,j,τ,θ,e,l,n,v,c,t,o,s,
    ⟨h.coeff,c.abelian D E ab,y,o.1,o.laws D E t.1 c h.coeff k,eq⟩,z,
    fun _ _ _ _ _ exp ha law => limit_midpoints G D E exp law ha power t ultra l c o s⟩

theorem law_compression (gch : M.GCH) (small : Below M R) (h : NormSpace G Q R f g w σ d) :
    ∃ E : GroupCode M, ∃ θ e, M.AtMost E.carrier M.K ∧ NormSpace E Q R f g w θ e ∧
      Definite E Q e ∧ PreservesLaws G E Q R d σ f e θ ∧ ReceivesLengths G E Q R σ θ d e := by
  obtain ⟨_,_,_,_,_,i⟩ := length_witness G gch small h.norm.norm h.action
  obtain ⟨_,j0,x,y,axis,k⟩ := bounded_carrier G i (h.bounds G)
  obtain ⟨D,rfl,p⟩ := j0.group G
  have u := i.witness.ultra
  obtain ⟨E,_,_,_,_,θ,e,l,n,v,c,t,o,s,a,z,laws⟩ := preserving_power G D h u p x k
  refine ⟨E,θ,e,ZFCModel.trans (sub_bound c.reps.sub) y,a,z,laws,?_⟩
  rintro J ρ d' sz act sep ⟨α,copy⟩
  obtain ⟨_,row⟩ := length_row G D i p h.norm.norm t axis sz copy.embedding.1.1
  exact copy_through J G D E h.norm p u l n v c a.norm s t.1 o sep act copy row

end IU1796.History
