import TreeGather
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

open IU11121.Forcing IU11121.Extension SyntaxAll
namespace Construction
variable {φ₀ ψ₀ : Formula} {Ω o h M T' D' A' : V.obj}

theorem spec_test (m : Spec V P E a N R T D₀) :
    Row V D₀ a p (V.ordered x y) ↔
      V.mem p P ∧ Kid V N x ∧ Kid V N y ∧ test V E R p x y := by
  refine (m.2 _ _).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨u,v,e,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact k
  exact fun h => ⟨_,_,rfl,h⟩

theorem local_rules (j : Describes Graph ψ₀)
    (h : Presented V P E) (m : Spec V P E a N R T D₀)
    (c : Chosen V ψ₀ P E V.omega V.empty R) : Law V P E a T D₀ := by
  obtain ⟨O,Z,rfl,rfl⟩ := SyntaxAll.realize h
  obtain ⟨_,_,_,_,s,_⟩ := c
  refine ⟨?_,?_,?_⟩
  · intro p q x hp hq e v
    obtain ⟨_,k,b⟩ := (m.1 _ _).mp v
    have t := (Z.edge _ _).mp e
    have u := (interpret_iff Z (.mem 0 1) (push x (V.env N)) t.2.1).mp b
    exact (m.1 _ _).mpr ⟨hq,k,(interpret_iff Z _ _ t.1).mpr (IU11121.Forcing.monotone O _ _ u t)⟩
  · intro x y p q hp hq e v
    obtain ⟨_,k,l,b⟩ := (spec_test m).mp v
    have t := (Z.edge _ _).mp e
    have u := (interpret_iff Z _ _ t.2.1).mp b
    exact (spec_test m).mpr ⟨hq,k,l,(interpret_iff Z _ _ t.1).mpr
      (IU11121.Forcing.monotone O _ _ u t)⟩
  intro p x y z hp e f
  obtain ⟨_,k,_,b⟩ := (spec_test m).mp e
  obtain ⟨_,_,l,d⟩ := (spec_test m).mp f
  exact (spec_test m).mpr ⟨hp,k,l,pool_law V j _ _ h _ _ s p x y z hp b d⟩

theorem cell_rules (j : Describes Graph ψ₀) (m : Cell V φ₀ ψ₀ Ω V.omega V.empty a T D₀) :
    ∃ P E, Site V Ω V.omega a T D₀ P E ∧ Law V P E a T D₀ := by
  obtain ⟨_,_,_,_,s,h,_,c,t⟩ := m
  exact ⟨_,_,s,local_rules j h t c⟩

theorem shorten_on (m : On V V.omegaTwo V.omega a T p) (l : V.mem x a)
    (o : V.Ordinal a) (f : Bank13B2.Prefix V p x q) :
    On V V.omegaTwo V.omega x T q := by
  obtain ⟨h,i,j⟩ := graph_prefix (M := V) ⟨m.1,m.2.1,m.2.2.1⟩ f
  refine ⟨h,i,j,prefix_early f,?_⟩
  intro y v t
  obtain ⟨k,w⟩ := (restrict_pair f _ _).mp t
  obtain ⟨b,g,d⟩ := m.2.2.2.2 _ _ k
  exact ⟨_,(Bank13B2.shorten f ((ord_mem o l).1 _ w)).mpr g,d⟩
end Construction

end IU13B2.Dyadic.InternalTree
