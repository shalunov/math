import RelaySupportFork
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem support_fork_dense
    (sys : System V P L T D₀ φ ψ) (o : V.Ordinal J) (t : V.sub J V.omegaTwo)
    (lim : NoLast V J) (r : Cut V P J R)
    (m : V.mem p R) (d : supportFork V J R L p X) : DenseOn V R L X := by
  refine ⟨fun _ u => ((d _).mp u).1,?_⟩
  intro q i
  by_contra h
  obtain ⟨a,b⟩ := (r _).mp m
  obtain ⟨u,_⟩ := (r _).mp i
  have conflict : CompatibleCuts V P L p q := by
    intro x v w k z j l
    have y := b _ v
    have y' := lim _ y
    have w₀ := prefix_condition sys.iter a (ord_mem o y') k
    have w₁ := (r _).mpr ⟨w₀,fun _ n => o.1 _ y' _ (prefix_early k _ n)⟩
    obtain ⟨z',k'⟩ := prefix_exists V z J
    have z₀ := prefix_condition sys.iter j o k'
    have z₁ := (r _).mpr ⟨z₀,prefix_early k'⟩
    have zq := (sys.iter.order _ _ z₀ u).mpr (below_restrict o k'
      ((sys.iter.order _ _ j u).mp l) ((r _).mp i).2)
    by_contra miss
    refine h ⟨_,(d _).mpr ⟨z₁,.inr ⟨_,y,_,y',_,w₁,v,rfl,k,?_⟩⟩,zq⟩
    rintro ⟨e,h₀,b₀,c₀⟩
    obtain ⟨g,l'⟩ := prefix_exists V e (V.succ x)
    have e₀ := ((r _).mp h₀).1
    have g₀ := prefix_condition sys.iter e₀ (ord_mem o y') l'
    have gw := (sys.iter.order _ _ g₀ w₀).mpr
      (below_restrict (ord_mem o y') l' ((sys.iter.order _ _ e₀ w₀).mp c₀) (prefix_early k))
    obtain ⟨z'',kk⟩ := prefix_exists V z (V.succ x)
    have k'' := (sys.iter.projections.restrict _ (t _ y') _ _ j kk)
    have sg : Bank13B2.Prefix V z' (V.succ x) z'' := by
      intro x'
      rw [kk,k']
      exact ⟨fun ⟨m,u,v,e,b⟩ => ⟨⟨m,u,v,e,o.1 _ y' _ b⟩,u,v,e,b⟩,
        fun ⟨⟨m,_⟩,c⟩ => ⟨m,c⟩⟩
    obtain ⟨_,j',q',e'⟩ := k''.2.2.2 _ g₀ (prefix_early l')
      (restrict_edge sys.iter (ord_mem o y') z₀ e₀ b₀ l' sg)
    exact miss ⟨_,j',q',sys.iter.transitive _ _ _ j' g₀ w₀ e' gw⟩
  obtain ⟨_,i',l',j'⟩ := restrict_common sys.iter o r m i (common_of_cuts sys a u conflict)
  exact h ⟨_,(d _).mpr ⟨i',.inl l'⟩,j'⟩

end IU13B2.Dyadic.InternalTree.Loom
