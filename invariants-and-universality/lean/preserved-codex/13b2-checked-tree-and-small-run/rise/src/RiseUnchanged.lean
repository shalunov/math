import RisePure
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

theorem fixed_prefix (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P (V.succ a) R) (u : Lift V Q R L a A)
    (i : V.mem p R) (j : V.mem p A) (l₀ : Bank13B2.Prefix V p a x)
    (b₀ : Reading.Master V Q L A b) (bx : V.atPair L b x) :
    (∃ q w, V.atPair L q p ∧ Bank13B2.Prefix V q a b ∧ V.atPair q a w ∧ Reading.Master V R L A q) ↔
      ∃ n, V.atPair T b (V.ordered a n) := by
  constructor
  · rintro ⟨q,w,_,pr,v,h⟩
    exact ⟨_,last_row sys.iter ((k _).mp h.1).1 pr v⟩
  rintro ⟨n,t⟩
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
  exact patch_successor sys ha l k e h c d z u i j l₀ b₀ bx t

theorem present_successor (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P (V.succ a) R) (u : Lift V Q R L a A)
    (i : V.mem p R) (j : V.mem p A) (l₀ : Bank13B2.Prefix V p a x)
    (b₀ : Reading.Master V Q L A b) (bx : V.atPair L b x) (v : support V p a) :
    ∃ q w, V.atPair L q p ∧ Bank13B2.Prefix V q a b ∧ V.atPair q a w ∧ Reading.Master V R L A q := by
  obtain ⟨_,z⟩ := v
  have y := ((k _).mp i).1
  have t := (l _).mpr ⟨prefix_condition sys.iter y (ord_mem V.laws.omegaTwo_spec.1.1 ha) l₀,
    prefix_early l₀⟩
  exact (fixed_prefix sys ha l k u i j l₀ b₀ bx).mpr ⟨_,strengthen_t sys.iter ha l t b₀.1 bx
    (last_row sys.iter y l₀ z)⟩

end IU13B2.Dyadic.InternalTree.Rise
