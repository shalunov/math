import RiseForceEdge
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
variable {h : V.obj}


theorem follow (it : Iteration V P L T D₀) (i₀ : V.mem i V.omegaTwo)
    (j₀ : V.mem j V.omegaTwo) (a : V.mem x V.omegaTwo) (q₀ : V.mem q R) (jx : V.sub j x)
    (c : Cut V P i Q) (u : Cut V P j R)
    (m : Front V P Q L A i b F) (n : Front V P R L A j q B)
    (l : Carries V L F B) (e : V.atPair F t d)
    (z₀ : V.mem z P) (z₁ : early V z x) (zt : V.atPair L z t) (zq : V.atPair L z q) :
    ∃ y p v, V.mem y P ∧ early V y x ∧ V.atPair L y z ∧ V.atPair B p v ∧
      V.atPair L y p ∧ V.atPair L v d := by
  have oj := ord_mem V.laws.omegaTwo_spec.1.1 j₀
  obtain ⟨K,k⟩ := cut_exists V P x
  obtain ⟨w,h⟩ := prefix_exists V z j
  have w₀ := (u _).mpr ⟨prefix_condition it z₀ oj h,prefix_early h⟩
  obtain ⟨p,v,g,r,r₀,rw,rp⟩ := n.2.2 _ w₀
    (compress it j₀ z₀ h ((u _).mp q₀).1 ((u _).mp q₀).2 zq)
  have rx := cut_inside u k jx
  obtain ⟨y,y₀,yz,yr⟩ := restrict_common it (ord_mem V.laws.omegaTwo_spec.1.1 a) k
    ((k _).mpr ⟨z₀,z₁⟩) (rx _ r₀) (past it z₀ j₀ u h r₀ rw)
  obtain ⟨s,d',g',ps,vd⟩ := l p v g
  obtain ⟨y₁,ey⟩ := (k _).mp y₀
  have p₀ := ((u _).mp (n.1 _ _ g).1).1
  have yp := it.transitive _ _ _ y₁ ((u _).mp r₀).1 p₀ yr rp
  have si := (m.1 _ _ g').1
  have ti := (m.1 _ _ e).1
  have ys := it.transitive _ _ _ y₁ p₀ ((c _).mp si).1 yp ps
  have yt := it.transitive _ _ _ y₁ z₀ ((c _).mp ti).1 yz zt
  obtain ⟨y',pr⟩ := prefix_exists V y i
  have eq := m.2.1 _ _ _ _ g' e ⟨_,(c _).mpr
    ⟨prefix_condition it y₁ (ord_mem V.laws.omegaTwo_spec.1.1 i₀) pr,prefix_early pr⟩,
    compress it i₀ y₁ pr ((c _).mp si).1 ((c _).mp si).2 ys,
    compress it i₀ y₁ pr ((c _).mp ti).1 ((c _).mp ti).2 yt⟩
  exact ⟨_,_,_,y₁,ey,yz,g,yp,eq ▸ vd⟩

end IU13B2.Dyadic.InternalTree.Rise
