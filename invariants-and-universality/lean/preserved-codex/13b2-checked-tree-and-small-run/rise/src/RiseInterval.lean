import RiseBlend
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

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}

theorem unit_interval (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (cp : Reading.ClosedPrefixes V A) (sa : V.mem (V.succ a) A) (u : Propagate V P L a A) :
    Reaches V P L A a (V.succ a) := by
  intro Q R l k b F m j
  obtain ⟨X,E,N,J,s,h,c,d,z⟩ := sys.cells _ ha
  have f := restricted_site sys.base s ha
  have eq := V.laws.ext X Q fun p => (f p).trans (l p).symm
  subst X
  have e : Restricted V L Q E := by
    intro p q
    constructor
    · intro r
      obtain ⟨i,l'⟩ := h.2.1 _ _ r
      exact ⟨i,l',(sys.base.2.2 _ _ ((l _).mp i).1 ((l _).mp l').1).mpr ((s.2.2 _ _ i l').mp r)⟩
    rintro ⟨i,l',r⟩
    exact (s.2.2 _ _ i l').mpr ((sys.base.2.2 _ _ ((l _).mp i).1 ((l _).mp l').1).mp r)
  exact tracked_successor sys ha l k e h c d z cp sa (u Q R l k) m j

theorem past (it : Iteration V P L T D₀) (m : V.mem p P)
    (o : V.mem i V.omegaTwo) (t : Cut V P i Q) (c : Bank13B2.Prefix V p i x)
    (h : V.mem y Q) (l : V.atPair L y x) : Bank13B2.common V P L p y :=
  (it.projections.restrict i o _ _ m c).2.2.2 y ((t _).mp h).1 ((t _).mp h).2 l

theorem advance (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P j R) (o : V.Ordinal j) (s : V.sub a j)
    (m : Front V P Q L A a b F) (q₀ : V.mem q R)
    (pr : Bank13B2.Prefix V q a b) (t : Tracks V R L j q F)
    (x₀ : V.mem x R) (xq : V.atPair L x q) :
    ∃ u d y, V.atPair F u d ∧ V.mem y R ∧ V.atPair L y x ∧ V.atPair L y u ∧ Fits V L j y d := by
  have p := ((k _).mp x₀).1
  obtain ⟨w,h⟩ := prefix_exists V x a
  have a₀ := ord_mem V.laws.omegaTwo_spec.1.1 ha
  have w₀ := (l _).mpr ⟨prefix_condition it p a₀ h,prefix_early h⟩
  have wb := restrict_edge it a₀ ((k _).mp q₀).1 p xq h pr
  obtain ⟨u,d,b',z,z₀,zw,zu⟩ := m.2.2 _ w₀ wb
  have c := cut_inside l k s
  obtain ⟨y,y₀,yx,yz⟩ := restrict_common it o k x₀ (c _ z₀) (past it p ha l h z₀ zw)
  have h₁ := cut_order it.orderOn k
  have yu := h₁.transitive _ _ _ y₀ (c _ z₀) (c _ (m.1 _ _ b').1) yz zu
  exact ⟨u,d,y,b',y₀,yx,yu,t _ _ b' _ y₀ (h₁.transitive _ _ _ y₀ x₀ q₀ yx xq) yu⟩

end IU13B2.Dyadic.InternalTree.Rise
