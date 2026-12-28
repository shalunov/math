import TreeObservations
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

theorem reader (Z : Presentation O) (u : DigitTable Z V.omega τ U)
    (s : Schedule V Z.carrier Z.edges U f g S) (l : V.sub S A)
    (m : V.Map b V.omega A) (o : V.Onto b V.omega A) :
    ∃ π d r t, Reader Z A b π τ d r t := by
  obtain ⟨π,k⟩ := grid_exists V
  obtain ⟨r,a,c⟩ := Cross.matrix k b b
  obtain ⟨t,w,y⟩ := Cross.matrix k b f
  obtain ⟨d,e⟩ := V.cut V.omega (push b (push Z.carrier (V.env Z.edges)))
    (fun s => ∃ D, V.atPair (s 1) (s 0) D ∧ DenseOn V (s 2) (s 3) D)
    (by unfold DenseOn; int16410)
  have z (i) : V.mem i d ↔ V.mem i V.omega ∧ DenseOn V Z.carrier Z.edges (V.app b i) := by
    refine (e i).trans (and_congr_right fun hi => ?_)
    constructor
    · rintro ⟨_,j,d⟩
      change V.atPair b i _ at j
      rw [map_at m j]
      exact d
    exact fun h => ⟨_,(m.2 _ hi).2,h⟩
  have test (G : Set V.obj) : Accept V π d r (Stream V b G) ↔ Hits V Z.carrier Z.edges A G := by
    constructor
    · intro h D p q
      obtain ⟨i,j,rfl⟩ := o _ p
      exact (scan_matrix m o m c i j).mp (h _ ((z _).mpr ⟨j,q⟩))
    intro h i e
    obtain ⟨j,q⟩ := (z _).mp e
    exact (scan_matrix m o m c i j).mpr (h _ (m.2 _ j).1 q)
  refine ⟨π,d,r,t,m,o,k,(V.laws.power_spec _ _).mpr (fun _ h => ((z _).mp h).1),a,w,test,?_⟩
  intro G h p i j
  exact (observed Z u s l h ((test _).mp p) j).trans (scan_matrix m o s.1 y i j).symm

theorem stream_real (Z : Presentation O) (h : Generic O G) (m : V.Map b V.omega A) :
    ∃ c, (extension Z h).mem c (C (extension Z h)) ∧
      ∀ i, V.mem i V.omega → ((extension Z h).mem (check Z h i) c ↔ i ∈ Stream V b G) := by
  let M := extension Z h
  let e := checkInclusion Z h
  obtain ⟨c,u⟩ := M.cut M.omega (push (e.j b) (M.env (filterObj Z h)))
    (fun s => ∃ x, M.atPair (s 1) (s 0) x ∧ M.mem x (s 2)) (by int16410)
  refine ⟨c,(M.laws.power_spec _ _).mpr (fun _ w => ((u _).mp w).1),?_⟩
  intro i j
  have k : M.mem (e.j i) M.omega := e.natural ▸ (e.mem _ _).mpr j
  have a := lift_map e m
  have t := lift_app e m j
  refine (u (e.j i)).trans ?_
  constructor
  · rintro ⟨_,x,p,s⟩
    change (extension Z h).atPair (e.j b) (e.j i) x at p
    change (extension Z h).mem x (filterObj Z h) at s
    rw [←map_at a p,t] at s
    exact ⟨j,(in_filter Z h _).mp s⟩
  intro l
  exact ⟨k,_,(e.graph _ _ _).mpr (m.2 _ j).2,(in_filter Z h _).mpr l.2⟩
end Reading

end IU13B2.Dyadic.InternalTree
