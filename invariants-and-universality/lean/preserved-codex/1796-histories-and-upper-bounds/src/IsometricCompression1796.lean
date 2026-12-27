import SignedCopies1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R S A d e f g w σ θ τ : M.obj} (G E : GroupCode M)

/-- The conclusion records the particular signed action, the exact
    norm cut, and all distances. -/
def ReceivesSigned (Q R S σ θ d e : M.obj) :=
  ∀ (J : GroupCode M) ρ α n, M.AtMost J.carrier M.K → Action J R ρ →
    SignedAction J Q R S ρ α → Definite J Q n → (∃ h, LinearCopy J G R ρ σ n d h) →
    ∃ i, LinearCopy J E S α θ n e i ∧ ∀ x y, M.mem x J.carrier → M.mem y J.carrier →
      M.app e (difference E (M.app i x) (M.app i y)) = M.app n (difference J x y)

structure NormSpace (Q R f g w σ d : M.obj) : Prop where
  coeff : Coefficients M Q R f g w
  abelian : Abelian G
  norm : CutNorm G Q R f d
  action : Action G R σ
  laws : ScalarLaws G Q R f g w σ
  homogeneous : Homogeneous G R g σ d

theorem NormSpace.bounds (h : NormSpace G Q R f g w σ d) :
    LengthRules G Q R d σ f g :=
  ⟨h.coeff.add,h.coeff.times,h.coeff.line,h.norm.norm,h.action,
    h.norm.symm,h.norm.triangle,h.homogeneous⟩

/-- The input may be arbitrarily large. No completeness, Clarkson or
    universality assumption enters this reduction. -/
theorem isometric_compression (gch : M.GCH) (small : Below M R)
    (src : NormSpace G Q R f g w σ d) (signed : SignedLine M Q R S) (absolute : Magnitude M S R A) :
    ∃ E : GroupCode M, ∃ τ θ e t z,
      M.AtMost E.carrier M.K ∧ NormSpace E Q R f g w τ e ∧ Definite E Q e ∧
      SignedAction E Q R S τ θ ∧
      (∀ a x, M.mem a S → M.mem x E.carrier →
        M.app e (joinVal M θ a x) = joinVal M g (M.app A a) (M.app e x)) ∧
      LocalNorm E Q R f e t z ∧ Metrizable E t ∧ WeightLE E t M.K ∧
      ReceivesLengths G E Q R σ τ d e ∧ ReceivesSigned G E Q R S σ θ d e := by
  have h := src.bounds G
  have c := src.coeff
  obtain ⟨V,F,N,W,U,i⟩ := length_witness G gch small h.norm h.scale
  obtain ⟨B,j0,x,y,axis,k⟩ := bounded_carrier G i h
  obtain ⟨D,rfl,p⟩ := j0.group G
  have u := i.witness.ultra
  have comm := p.abelian G D src.abelian
  obtain ⟨b,v⟩ := limit_graph h.add.1 h.line u h.norm p.map k
  have l := limit_norm G D p u v src.norm
  obtain ⟨r,m⟩ := cut_distance D l
  obtain ⟨E,j,s⟩ := separated_group D (m.pre D l comm)
  obtain ⟨e,n,defi,q⟩ := quotient_length D E l m comm s
  obtain ⟨t,z,d'⟩ := local_norm E l m s n q comm
  obtain ⟨τ,g'⟩ := scalar_graph G D p h.scale x
  have h' := g'.laws G D p c src.laws
  have o := scale_bound G D p g' u v h
  obtain ⟨θ,t'⟩ := push_action D E o l m g'.1 (h'.respects D g'.1) h.times s
  have size := ZFCModel.trans (sub_bound s.reps.sub) y
  have scale := t'.scale D E g'.1 (limit_scale G D p g' u v h l h') s q
  obtain ⟨φ,φ'⟩ := signed_action E signed t'.1
  have host : NormSpace E Q R f g w θ e :=
    ⟨c,s.abelian D E comm,n,t'.1,t'.laws D E g'.1 s c h',scale⟩
  have recv : ReceivesLengths G E Q R σ θ d e := by
    rintro J ρ z' sz action sep ⟨α,copy⟩
    obtain ⟨β,row⟩ := length_row G D i p h.norm g' axis sz copy.embedding.1.1
    exact copy_through J G D E src.norm p u v l m s n q g'.1 t' sep action copy row
  refine ⟨E,θ,φ,e,t,z,size,host,defi,φ',φ'.absolute E signed absolute t'.1 n scale,
    d',metrizable_gauge E d'.2.1,weight_small E M.laws.K_spec.1 d'.2.1 size,recv,?_⟩
  intro J ρ α n' sz action sa sep input
  obtain ⟨i',a⟩ := recv J ρ n' sz action sep input
  exact ⟨i',a.signed J E signed sa φ' action,fun _ _ hx hy => a.distance J E hx hy⟩

end IU1796.History
