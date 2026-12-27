import PushScalars1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G E : GroupCode M) {Q R f g w τ σ d e t b : M.obj}

def LocalNorm (Q R f d t b : M.obj) :=
  CutNorm G Q R f d ∧ LeftGauge G t b ∧ ∃ c : Radius M,
    ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ r : Radius M, r.le c →
      (r.small b x y ↔ M.mem (frac r) (M.app d (difference G x y)))

theorem local_norm {D : GroupCode M} {j : M.obj} (h : CutNorm D Q R f d)
    (v : NormDistance D d b) (s : Separation D E b j)
    (n : CutNorm E Q R f e) (q : ∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app d x)
    (ab : Abelian D) : ∃ t z, LocalNorm E Q R f e t z := by
  obtain ⟨c,l⟩ := smaller_radius (twoRadius M)
  obtain ⟨t,z,k,r⟩ := quotient_gauge D E (v.pre D h ab) s l
  refine ⟨t,z,n,k,c,?_⟩
  intro x y hx hy a ha
  obtain ⟨u,hu,rfl⟩ := s.onto D E _ hx
  obtain ⟨w,hw,rfl⟩ := s.onto D E _ hy
  have k' : difference E (M.app j u) (M.app j w) = M.app j (difference D u w) := by
    unfold difference
    rw [s.hom.2.2 _ _ (inverse_mem D hu) hw,s.inv _ hu]
  rw [k',q _ (delta_mem D hu hw),r _ _ hu hw]
  constructor
  · intro p
    exact (v _ _ hu hw a).mp (p.test D (v.pre D h ab) hu hw ha)
  · intro p
    obtain ⟨i,m,o⟩ := (h.cut D (delta_mem D hu hw)).round a p
    exact .inr ⟨i,m,(v _ _ hu hw _).mpr o⟩

def ReceivesLengths (Q R σ τ d e : M.obj) :=
  ∀ (J : GroupCode M) ρ n, M.AtMost J.carrier M.K → Action J R ρ →
    Definite J Q n → (∃ h, LinearCopy J G R ρ σ n d h) →
    ∃ i, LinearCopy J E R ρ τ n e i

/-- Internal compression of one additive structure of arbitrary size.
    The result has a definite norm, pointwise scalar identities and an
    upper estimate for scalar multiplication. The output is independent
    of the choice of any one subspace. -/
theorem length_compression (gch : M.GCH) (small : Below M R)
    (h : LengthRules G Q R d σ f g) (ab : Abelian G) (zero : M.app d G.id = Q)
    (one : M.mem w R) (ow : ∀ r : Radius M, M.mem (frac r) w ↔ Strict (unitRadius M) r)
    (laws : ScalarLaws G Q R f g w σ) :
    ∃ E : GroupCode M, ∃ τ e t z, M.AtMost E.carrier M.K ∧ Abelian E ∧
      LocalNorm E Q R f e t z ∧ Definite E Q e ∧ Action E R τ ∧ ScalarLaws E Q R f g w τ ∧
      ScaleBound E R g τ e ∧ WeightLE E t M.K ∧ ReceivesLengths G E Q R σ τ d e := by
  have c : Coefficients M Q R f g w := ⟨h.line,h.add,h.times,one,ow⟩
  have a : CutNorm G Q R f d := ⟨h.line,h.add,h.norm,zero,h.inv,h.triangle⟩
  obtain ⟨V,F,N,W,U,i⟩ := length_witness G gch small h.norm h.scale
  obtain ⟨B,j0,x,y,axis,k⟩ := bounded_carrier G i h
  obtain ⟨D,rfl,p⟩ := j0.group G
  have u := i.witness.ultra
  have comm := p.abelian G D ab
  obtain ⟨b,v⟩ := limit_graph h.add.1 h.line u h.norm p.map k
  have l := limit_norm G D p u v a
  obtain ⟨r,m⟩ := cut_distance D l
  obtain ⟨E,j,s⟩ := separated_group D (m.pre D l comm)
  obtain ⟨e,n,defi,q⟩ := quotient_length D E l m comm s
  obtain ⟨t,z,d'⟩ := local_norm E l m s n q comm
  obtain ⟨τ,g'⟩ := scalar_graph G D p h.scale x
  have h' := g'.laws G D p c laws
  have o := scale_bound G D p g' u v h
  obtain ⟨θ,t'⟩ := push_action D E o l m g'.1 (h'.respects D g'.1) h.times s
  have size := ZFCModel.trans (sub_bound s.reps.sub) y
  refine ⟨E,θ,e,t,z,size,s.abelian D E comm,d',defi,t'.1,t'.laws D E g'.1 s c h',
    t'.bound D E g'.1 o s q,weight_small E M.laws.K_spec.1 d'.2.1 size,?_⟩
  rintro J ρ z' sz action sep ⟨α,copy⟩
  obtain ⟨β,row⟩ := length_row G D i p h.norm g' axis sz copy.embedding.1.1
  exact copy_through J G D E a p u v l m s n q g'.1 t' sep action copy row

end IU1796.History
