import TreeIndex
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

variable {Z : V.obj}

theorem pass_iff {M : Presentation O} (t : Reader M A b π τ d r v)
    (s : Masks V M.carrier M.edges a b π X Y Z) (l : ∀ p ∈ G, V.mem p A) :
    Pass V π d r X Y (Stream V b G) ↔ LocalFilter V M.carrier M.edges A G := by
  have m := t.domain
  have o := t.full
  constructor
  · rintro ⟨i,⟨n,w,y⟩,h,j,e⟩
    refine ⟨?_,⟨_,y⟩,?_,?_,(t.test _).mp e⟩
    · intro p hp
      have u := l p hp
      obtain ⟨k,b,rfl⟩ := o p u
      exact ⟨u,(s.carrier _ b).mp (i _ ⟨b,hp⟩).2⟩
    · intro p hp q r b g
      obtain ⟨f,u,rfl⟩ := o p (l _ hp)
      obtain ⟨k,w,rfl⟩ := o q r
      exact (h _ ⟨u,hp⟩ _ w ((s.carrier _ w).mpr b) ((s.edge _ _ u w).mpr g)).2
    intro p hp q hq
    obtain ⟨f,u,rfl⟩ := o p (l _ hp)
    obtain ⟨k,z,rfl⟩ := o q (l _ hq)
    obtain ⟨i,⟨a,p⟩,l,r⟩ := j _ ⟨u,hp⟩ _ ⟨z,hq⟩
    exact ⟨_,p,(s.edge _ _ a u).mp l,(s.edge _ _ a z).mp r⟩
  intro g
  refine ⟨?_,?_,?_,?_,(t.test _).mpr g.meets⟩
  · rintro i ⟨j,k⟩
    exact ⟨j,(s.carrier _ j).mpr (g.inside _ k).2⟩
  · obtain ⟨p,hp⟩ := g.inhabited
    obtain ⟨k,v,rfl⟩ := o _ (l _ hp)
    exact ⟨_,v,hp⟩
  · rintro i ⟨u,h⟩ j w n k
    exact ⟨w,g.weak _ h _ (m.2 _ w).1 ((s.carrier _ w).mp n) ((s.edge _ _ u w).mp k)⟩
  rintro i ⟨u,h⟩ j ⟨w,z⟩
  obtain ⟨p,k,g₀,g₁⟩ := g.directed _ h _ z
  obtain ⟨n,e,rfl⟩ := o _ (l _ k)
  exact ⟨_,⟨e,k⟩,(s.edge _ _ e u).mpr g₀,(s.edge _ _ e w).mpr g₁⟩

theorem stream_sub (m : V.Map b V.omega A) : Stream V b (Trace V A G) = Stream V b G := by
  ext i
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(m.2 _ h.1).1,h.2⟩⟩

theorem true_test {M : Presentation O} (t : Reader M A b π τ d r v)
    (s : Masks V M.carrier M.edges a b π X Y Z) (p : V.mem M.carrier A)
    (k : Tests V M.carrier M.edges A) (g : Generic O G) :
    Pass V π d r X Y (Stream V b G) ↔ Hits V M.carrier M.edges A G := by
  constructor
  · exact fun h => (t.test _).mp h.2.2.2.2
  intro u
  rw [←stream_sub t.domain]
  exact (pass_iff t s (fun _ h => h.1)).mpr (trace_filter (graph_order M) k p (to_meets M g) u)
end Reading

end IU13B2.Dyadic.InternalTree
