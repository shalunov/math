import DenseCopies1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- All arithmetic and exponent tables in this statement are constructed
    in M. A source is an arbitrary single normed additive structure, not a
    previously chosen universal space. Only its subspaces are covered. -/
theorem internal_length_stage (M : ZFCModel.{0}) (gch : M.GCH) :
    ∃ Q R S A f g w half two T U, Fractions M Q ∧ Coefficients M Q R f g w ∧
      SignedLine M Q R S ∧ Magnitude M S R A ∧ Below M R ∧ Below M S ∧
      M.mem half R ∧ (∀ r, M.mem (frac r) half ↔ Strict (reciprocal (twoRadius M)) r) ∧
      M.mem two R ∧ (∀ r, M.mem (frac r) two ↔ Strict (twoRadius M) r) ∧
      RowPowers M Q T U ∧
      ∀ p, M.mem p R → M.sub p two → p ≠ two →
      ∃ P, Exponent M Q R T U p f P ∧
      ∀ (G : GroupCode M) σ d, NormSpace G Q R f g w σ d →
        (∀ x y, M.mem x G.carrier → M.mem y G.carrier →
          (MidpointTest G d f P σ half x y ↔
            ClarksonProbe M U p (M.app d x) (M.app d y)
              (M.app d (joinVal M σ half (G.prod x y)))
              (M.app d (joinVal M σ half (G.prod x (G.inverse y)))))) ∧
        ∃ E : GroupCode M, ∃ τ θ e t z, M.AtMost E.carrier M.K ∧
          NormSpace E Q R f g w τ e ∧ Definite E Q e ∧ SignedAction E Q R S τ θ ∧
          (∀ b x, M.mem b S → M.mem x E.carrier →
            M.app e (joinVal M θ b x) = joinVal M g (M.app A b) (M.app e x)) ∧
          CutComplete E e ∧ LocalNorm E Q R f e t z ∧ Metrizable E t ∧
          WeightLE E t M.K ∧ DensityLE E e M.K ∧
          DenseCopies G E Q R S f g w σ θ d e P half := by
  obtain ⟨Q,R,f,g,q,r,small,_,plus,times,_,_⟩ := positive_reals M gch
  obtain ⟨S,s,ss⟩ := signed_line Q small
  obtain ⟨A,a⟩ := s.absolute
  obtain ⟨w,w',ow⟩ := principal q (unitRadius M)
  obtain ⟨half,h',oh⟩ := principal q (reciprocal (twoRadius M))
  obtain ⟨two,b',ob⟩ := principal q (twoRadius M)
  obtain ⟨T,U,u⟩ := powers q
  have h := (r _).mpr h'
  refine ⟨Q,R,S,A,f,g,w,half,two,T,U,q,⟨r,plus,times,(r _).mpr w',ow⟩,s,a,small,ss,h,oh,
    (r _).mpr b',ob,u,?_⟩
  intro p hp l k
  have v := (above_two_iff q b' ob ((r _).mp hp)).mpr ⟨l,k⟩
  obtain ⟨P,m,i⟩ := power_graph q u r hp v
  have z : Exponent M Q R T U p f P := ⟨q,r,u,hp,v,plus,m,i⟩
  refine ⟨P,z,?_⟩
  intro G σ d n
  exact ⟨fun _ _ x y => z.midpoint G n h x y,
    (complete_compression G gch small n s a).dense G (M.ground_sequences gch) s h P⟩

end IU1796.History
