import RiseFollow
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


theorem across (it : Iteration V P L T D₀) (a : V.mem x V.omegaTwo)
    (j₀ : V.mem j V.omegaTwo) (j₁ : V.mem x j) (c : Cut V P j R)
    (r₀ : V.mem r P) (pr : Bank13B2.Prefix V r x b)
    (z₀ : V.mem z P) (z₁ : early V z x) (zb : V.atPair L z b)
    (p₀ : V.mem p P) (p₁ : early V p x) (zp : V.atPair L z p)
    (q₀ : V.mem q R) (rq : V.atPair L r q)
    (e : V.atPair F p u) (u₀ : V.mem u P) (ud : V.atPair L u d)
    (d₀ : V.mem d P) (dv : V.atPair d x v) (g : Tracks V R L j q F) :
    ∃ w, V.atPair r x w ∧ (w = v ∨ Construction.Row V D₀ x z (V.ordered w v)) := by
  obtain ⟨y,y₀,yr,yz,k⟩ := local_replace it (ord_mem V.laws.omegaTwo_spec.1.1 a) r₀ pr z₀ z₁ zb
  have oj := ord_mem V.laws.omegaTwo_spec.1.1 j₀
  obtain ⟨s,l⟩ := prefix_exists V y j
  have s₀ := prefix_condition it y₀ oj l
  have yp := it.transitive _ _ _ y₀ z₀ p₀ (it.projections.restrict _ a _ _ y₀ yz).2.1 zp
  obtain ⟨q₂,q₁⟩ := (c _).mp q₀
  have sq := compress it j₀ y₀ l q₂ q₁ (it.transitive _ _ _ y₀ r₀ q₂ yr rq)
  have sp := compress it j₀ y₀ l p₀ (fun _ t => oj.1 _ j₁ _ (p₁ _ t)) yp
  have fit := g _ _ e _ ((c _).mpr ⟨s₀,prefix_early l⟩) sq sp
  obtain ⟨v',f,sv⟩ := fits_weaken it oj u₀ d₀ ud s₀ fit
  obtain ⟨w,h',t'⟩ := (it.order _ _ s₀ (prefix_condition it d₀ oj f)).mp sv x v
    ((restrict_pair f _ _).mpr ⟨dv,j₁⟩)
  refine ⟨w,(k _).mp ((restrict_pair l _ _).mp h').1,?_⟩
  rcases t' with t|⟨m,n,t⟩
  · exact .inl t
  have same := (Bank13B2.shorten l (oj.1 _ j₁)).mp n
  have eq := V.laws.ext m z fun i => (same i).trans (yz i).symm
  subst m
  exact .inr t

end IU13B2.Dyadic.InternalTree.Rise
