import PreservingPower1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R S A d σ w f g W V τ θ e : M.obj} (G D E : GroupCode M)

theorem law_completion (gch : M.GCH) (size : M.AtMost G.carrier M.K)
    (h : NormSpace G Q R f g w σ d) (defi : Definite G Q d) :
    ∃ E : GroupCode M, ∃ θ e t z, M.AtMost E.carrier M.K ∧ NormSpace E Q R f g w θ e ∧
      Definite E Q e ∧ CutComplete E e ∧ LocalNorm E Q R f e t z ∧
      PreservesLaws G E Q R d σ f e θ ∧ ∃ i, LinearCopy G E R σ θ d e i := by
  obtain ⟨U,u⟩ := free_omega M
  obtain ⟨D,p,a,full⟩ := all_bounded G (h.bounds G) u.ultra
  have card : M.AtMost D.carrier M.K := sequence_mono (M.ground_sequences gch) size p.map
  obtain ⟨E,b,r,j,_,θ,e,l,n,v,c,t,o,s,m,z,laws⟩ :=
    preserving_power G D h u.ultra p a (fun _ hx => ((full _).mp hx).2)
  obtain ⟨T,Z,loc⟩ := local_norm E n v c m.norm s (p.abelian G D h.abelian)
  obtain ⟨i,hi⟩ := cut_distance G h.norm
  obtain ⟨y,hy⟩ := cut_distance E m.norm
  have step : SequentialPower G D E Q R f d U b i r j e y := ⟨h.norm,hi,u,p,full,l,c,m.norm,s,hy⟩
  exact ⟨E,θ,e,T,Z,ZFCModel.trans (sub_bound c.reps.sub) card,m,z,step.complete G D E m.abelian,
    loc,laws,step.embedding G D E h.action t o defi⟩

def CompleteHost (Q R S A f g w σ d τ θ e T Z : M.obj) :=
  M.AtMost E.carrier M.K ∧ NormSpace E Q R f g w τ e ∧ Definite E Q e ∧
    SignedAction E Q R S τ θ ∧
    (∀ b x, M.mem b S → M.mem x E.carrier →
      M.app e (joinVal M θ b x) = joinVal M g (M.app A b) (M.app e x)) ∧
    CutComplete E e ∧ LocalNorm E Q R f e T Z ∧ Metrizable E T ∧
    WeightLE E T M.K ∧ DensityLE E e M.K ∧ PreservesLaws G E Q R d σ f e τ ∧
    ∀ P a, M.mem a R → DenseCopies G E Q R S f g w σ θ d e P a

theorem complete_host (gch : M.GCH) (small : Below M R) (h : NormSpace G Q R f g w σ d)
    (signed : SignedLine M Q R S) (absolute : Magnitude M S R A) :
    ∃ E : GroupCode M, ∃ τ θ e T Z, CompleteHost G E Q R S A f g w σ d τ θ e T Z := by
  obtain ⟨D,_,_,sz,hD,defD,law,recv⟩ := law_compression G gch small h
  obtain ⟨E,τ,e,T,Z,card,n,sep,c,l,hE,_,copy⟩ := law_completion D gch sz hD defD
  obtain ⟨θ,t⟩ := signed_action E signed n.action
  refine ⟨E,τ,θ,e,T,Z,card,n,sep,t,t.absolute E signed absolute n.action n.norm n.homogeneous,
    c,l,metrizable_gauge E l.2.1,weight_small E M.laws.K_spec.1 l.2.1 card,
    density_of_size E n.norm card,?_,?_⟩
  · intro B U p P a ex ha hm
    exact hE B U p P a ex ha (law B U p P a ex ha hm)
  intro P a ha J ρ α b j v k s input
  have size := density_size J (M.ground_sequences gch) j.norm v j.abelian k
  obtain ⟨_,q⟩ := recv J ρ b size j.action v input
  obtain ⟨i,r⟩ := q.comp D J E j.action copy
  have y := r.signed J E signed s t j.action
  exact ⟨i,y,fun _ _ hx hy => ⟨y.distance J E hx hy,mapped_pair E J s signed y ha f P hx hy⟩⟩

end IU1796.History
