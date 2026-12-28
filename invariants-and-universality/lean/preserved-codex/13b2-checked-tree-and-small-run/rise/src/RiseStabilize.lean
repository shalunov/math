import RiseChain
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open Cross
variable {I J₀ α₀ β₀ : V.obj}

theorem threaded_graph (it : Iteration V P L T D₀) (c : Chain V P L f g)
    (h : Threaded V f g q) : graphCS V q := by
  have row (i) (m : V.mem i V.omega) := ((it.conditions _).mp (c.rows.2 i m).1).1
  refine ⟨?_,?_,?_⟩
  · intro t v
    obtain ⟨_,_,_,_,_,_,e⟩ := (h _).mp v
    exact ⟨_,_,e⟩
  · intro x v w a b
    obtain ⟨i,m,l,u⟩ := (thread_at h).mp a
    exact (row i m).2.1 _ _ _ u ((stable c h m l).mp b)
  obtain ⟨B,b⟩ := V.cut V.omegaTwo (V.env q) (fun s => support V (s 1) (s 0))
    (by unfold support; int16410)
  refine ⟨B,fun _ u => ((b _).mp u).1,?_,?_⟩
  · obtain ⟨R,r⟩ := V.relate V.omega B (V.env g)
      (fun s => ∃ p, V.atPair (s 2) (s 0) p ∧ support V p (s 1)) (by unfold support; int16410)
    refine cover_bound (r := R) ⟨V.omega_card,.inl rfl⟩ (V.refl_bound V.omega) ?_ ?_
    · intro x m
      obtain ⟨v,e⟩ := ((b _).mp m).2
      obtain ⟨i,j,_,t⟩ := (thread_at h).mp e
      exact ⟨i,j,(r.2 _ _ j m).mpr ⟨_,(c.rows.2 _ j).2,v,t⟩⟩
    intro i m X l
    obtain ⟨_,_,k,w⟩ := (row i m).2.2
    refine ZFCModel.trans (sub_bound ?_) k
    intro x u
    obtain ⟨d,e⟩ := (l _).mp u
    obtain ⟨y,a,z⟩ := (r.2 _ _ m d).mp e
    change V.atPair g i y at a
    exact w _ (by rwa [map_at c.rows a])
  rintro x ⟨v,e⟩
  obtain ⟨i,m,t,_⟩ := (thread_at h).mp e
  exact (b _).mpr ⟨V.laws.omegaTwo_spec.1.1.1 _ (c.times.2 _ m).1 _ t,v,e⟩

theorem stable_below (c : Chain V P L f g) (h : Threaded V f g q)
    (m : V.mem i V.omega) (l : V.sub a (V.app f i)) :
    Bank13B2.Prefix V q a r ↔ Bank13B2.Prefix V (V.app g i) a r := by
  have eq (t) (u : ∃ x v, t = V.ordered x v ∧ V.mem x a) : V.mem t q ↔ V.mem t (V.app g i) := by
    obtain ⟨x,v,rfl,e⟩ := u
    exact stable c h m (l _ e)
  exact ⟨fun p t => (p t).trans (and_congr_left (eq t)),
    fun p t => (p t).trans (and_congr_left (fun u => (eq t u).symm))⟩

theorem thread_valid (it : Iteration V P L T D₀) (c : Chain V P L f g)
    (h : Threaded V f g q) : V.mem q P := by
  refine (it.conditions _).mpr ⟨threaded_graph it c h,?_⟩
  intro x v e
  obtain ⟨i,m,l,u⟩ := (thread_at h).mp e
  obtain ⟨r,t,w,d,k⟩ := ((it.conditions _).mp (c.rows.2 i m).1).2 _ _ u
  have z := ord_mem V.laws.omegaTwo_spec.1.1 (c.times.2 i m).1
  exact ⟨r,t,(stable_below c h m (z.1 _ l)).mpr w,d,k⟩

end IU13B2.Dyadic.InternalTree.Rise
