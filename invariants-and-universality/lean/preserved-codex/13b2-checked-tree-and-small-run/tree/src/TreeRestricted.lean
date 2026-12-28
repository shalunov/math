import TreeMeeting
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

def Trace (V : ZFCModel.{0}) (A : V.obj) (G : Set V.obj) : Set V.obj :=
  {p | V.mem p A ∧ p ∈ G}

structure LocalFilter (V : ZFCModel.{0}) (P L A : V.obj) (F : Set V.obj) : Prop where
  inside : ∀ p ∈ F, V.mem p A ∧ V.mem p P
  inhabited : F.Nonempty
  weak : ∀ p ∈ F, ∀ q, V.mem q A → V.mem q P → V.atPair L p q → q ∈ F
  directed : ∀ p ∈ F, ∀ q ∈ F, ∃ r ∈ F, V.atPair L r p ∧ V.atPair L r q
  meets : Hits V P L A F

theorem trace_filter (o : OrderOn V P L) (t : Tests V P L A) (p : V.mem P A)
    (g : Meets V P L G) (h : Hits V P L A G) : LocalFilter V P L A (Trace V A G) := by
  obtain ⟨x,m,k,_⟩ := h _ p ⟨fun _ u => u,fun _ u => ⟨_,u,o.refl _ u⟩⟩
  refine ⟨fun _ w => ⟨w.1,g.inside _ w.2⟩,⟨x,k,m⟩,fun _ w _ j i l =>
    ⟨j,g.weak _ _ w.2 i l⟩,?_,?_⟩
  · intro a u b v
    obtain ⟨D,c,e⟩ := t a b u.1 v.1
    obtain ⟨z,w,l,y⟩ := h _ c (fork_dense o e)
    refine ⟨z,⟨l,w⟩,((e _).mp y).2.resolve_right ?_⟩
    intro n
    obtain ⟨s,i,r,j⟩ := g.directed _ _ u.2 v.2
    obtain ⟨d,f,b,d'⟩ := g.directed _ _ w i
    exact n ⟨d,g.inside _ f,b,
      o.transitive _ _ _ (g.inside _ f) (g.inside _ i) (g.inside _ u.2) d' r,
      o.transitive _ _ _ (g.inside _ f) (g.inside _ i) (g.inside _ v.2) d' j⟩
  intro D c d
  obtain ⟨z,l,b,e⟩ := h _ c d
  exact ⟨_,⟨b,l⟩,b,e⟩

theorem trace_unique (o : OrderOn V P L) (t : Tests V P L A) {F : Set V.obj}
    (r : LocalFilter V P L A G) (s : LocalFilter V P L A F) (l : G ⊆ F) : G = F := by
  apply Set.Subset.antisymm l
  intro x k
  obtain ⟨D,i,z⟩ := t _ _ (s.inside _ k).1 (s.inside _ k).1
  obtain ⟨p,b,_,m⟩ := r.meets _ i (fork_dense o z)
  obtain ⟨q,j,w,e⟩ := s.directed _ (l b) _ k
  exact r.weak _ b _ (s.inside _ k).1 (s.inside _ k).2
    (((z _).mp m).2.resolve_right (fun n => n ⟨q,(s.inside _ j).2,w,e,e⟩)).1

theorem conditional_filter (o : OrderOn V P L) (t : Tests V P L A) (p : V.mem P A)
    (g : Meets V P L G) {F : Set V.obj} (l : Trace V A G ⊆ F) :
    (Hits V P L A G ∧ LocalFilter V P L A F) ↔
    (Hits V P L A G ∧ Trace V A G = F) := by
  exact and_congr_right fun h => ⟨fun r => trace_unique o t (trace_filter o t p g h) r l,
    fun e => e ▸ trace_filter o t p g h⟩
end Reading

end IU13B2.Dyadic.InternalTree
