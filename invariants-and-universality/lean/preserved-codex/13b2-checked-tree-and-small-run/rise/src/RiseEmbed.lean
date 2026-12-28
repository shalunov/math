import RiseDecor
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

theorem decode_unique (g : graphCS V p) (j : graphCS V q) (l : Decode V V.empty p d)
    (m : Decode V V.empty q d) : p = q := by
  have eq (x v) := (l x v).trans (m x v).symm
  apply V.laws.ext
  intro x
  constructor
  · intro h
    obtain ⟨_,_,rfl⟩ := g.1 _ h
    exact (eq _ _).mp h
  intro h
  obtain ⟨_,_,rfl⟩ := j.1 _ h
  exact (eq _ _).mpr h

theorem decode_small (z : Universe V k χ H) (g : graphCS V p) (l : Decode V V.empty p d)
    (m : V.mem d H) : V.mem p H := by
  obtain ⟨T,t,i,c⟩ := (z.member _).mp m
  obtain ⟨X,h⟩ := V.cartesian k k
  obtain ⟨U,u⟩ := V.cartesian T T
  have sub : V.sub p U := by
    intro w b
    obtain ⟨x,v,rfl⟩ := g.1 _ b
    obtain ⟨_,_,_,a,o,_,n,j⟩ := (l _ _).mp b
    obtain ⟨r,s⟩ := components t (t _ i _ a)
    exact (u _).mpr ⟨_,_,r,t _ (t _ (t _ s _ o) _ n) _ j,rfl⟩
  have size := ZFCModel.trans (product_bound u h c c) (V.square z.infinite h)
  refine closed_small z ?_ (ZFCModel.trans (sub_bound sub) size)
  intro w b
  obtain ⟨_,_,r,s,rfl⟩ := (u _).mp (sub _ b)
  exact z.ordered ((z.member _).mpr ⟨_,t,r,c⟩) ((z.member _).mpr ⟨_,t,s,c⟩)

theorem embed_small (z : Universe V k χ H) (g : ∀ p, V.mem p P → graphCS V p)
    (l : Embedded V P E V.empty) (m : V.mem J H) (d : DenseOn V P E J)
    (o : ∀ x y, V.mem x J → V.atPair E y x → V.mem y J) : V.mem P H := by
  obtain ⟨_,r⟩ := V.relate P J (V.env V.empty)
    (fun e => Decode V (e 2) (e 0) (e 1)) (by unfold Decode; int16410)
  change V.Rel P J _ (Decode V V.empty) at r
  have a := l J d o
  apply closed_small z
  · intro p i
    obtain ⟨_,j,e⟩ := a p i
    exact decode_small z (g _ i) e (z.transitive _ m _ j)
  exact ZFCModel.trans (disjoint_codes r a
    (fun _ _ _ i j _ => decode_unique (g _ i) (g _ j))) (small_mem z m)

end IU13B2.Dyadic.InternalTree.Rise
