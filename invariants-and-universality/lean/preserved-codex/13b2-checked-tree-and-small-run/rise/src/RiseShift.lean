import RiseInterval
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

def Pushes (V : ZFCModel.{0}) (L F q y d : V.obj) :=
  V.atPair L y q ∧ ∃ t, V.atPair F t d ∧ V.atPair L y t

theorem shift (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P j R) (o : V.Ordinal j) (s : V.sub a j)
    (m : Front V P Q L A a b F) (q₀ : V.mem q R)
    (pr : Bank13B2.Prefix V q a b) (t : Tracks V R L j q F) :
    ∃ B, Front V P R L A j q B ∧
      ∀ y d, V.mem y R → Pushes V L F q y d → V.atPair B y d := by
  obtain ⟨B,h⟩ := V.relate R P (push L (push F (V.env q))) (fun e =>
    Pushes V (e 2) (e 3) (e 4) (e 0) (e 1)) (by unfold Pushes; int16410)
  change V.Rel R P B (Pushes V L F q) at h
  have info (y d) (j : V.atPair B y d) : V.mem y R ∧ V.mem d P ∧ Pushes V L F q y d := by
    obtain ⟨_,_,i,u,e⟩ := h.1 _ j
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨i,u,(h.2 _ _ i u).mp j⟩
  have take (y d) (i : V.mem y R) (p : Pushes V L F q y d) : V.atPair B y d := by
    obtain ⟨_,e,_⟩ := p.2
    exact (h.2 _ _ i (m.1 _ _ e).2.2.1).mpr p
  refine ⟨B,⟨?_,?_,?_⟩,take⟩
  · intro y d e
    obtain ⟨i,w,u,z,v,r⟩ := info y d e
    exact ⟨i,u,w,(m.1 _ _ v).2.2.2.1,t _ _ v _ i u r⟩
  · rintro x d y d' u v ⟨z,i,zx,zy⟩
    obtain ⟨x₀,_,_,p,p₀,xp⟩ := info x d u
    obtain ⟨y₀,_,_,p',p₁,yp⟩ := info y d' v
    have c := cut_inside l k s
    have o₀ := cut_order it.orderOn k
    exact m.2.1 _ _ _ _ p₀ p₁ (restrict_common it (ord_mem V.laws.omegaTwo_spec.1.1 ha)
      l (m.1 _ _ p₀).1 (m.1 _ _ p₁).1 ⟨z,((k _).mp i).1,
        o₀.transitive _ _ _ i x₀ (c _ (m.1 _ _ p₀).1) zx xp,
        o₀.transitive _ _ _ i y₀ (c _ (m.1 _ _ p₁).1) zy yp⟩)
  intro x i u
  obtain ⟨z,d,y,v,n,r,g,_⟩ := advance it ha l k o s m q₀ pr t i u
  have o₀ := cut_order it.orderOn k
  exact ⟨_,_,take y d n ⟨o₀.transitive _ _ _ n i q₀ r u,z,v,g⟩,_,n,r,o₀.refl _ n⟩

theorem compose (it : Iteration V P L T D₀) (hi : V.mem i V.omegaTwo)
    (hj : V.mem j V.omegaTwo) (s : V.sub i j) (_u : V.sub j k)
    (a₀ : Reaches V P L A i j) (a₁ : Reaches V P L A j k) : Reaches V P L A i k := by
  intro Q S l h b F m c
  obtain ⟨R,r⟩ := cut_exists V P j
  obtain ⟨q,v,z,t⟩ := a₀ Q R l r b F m c
  have o := ord_mem V.laws.omegaTwo_spec.1.1 hj
  obtain ⟨B,w,y⟩ := shift it hi l r o s c v.1 z t
  obtain ⟨p,f,g,d⟩ := a₁ R S r h q B v w
  refine ⟨p,f,(Bank13B2.shorten g s).mp z,?_⟩
  intro x e a z i u' t'
  obtain ⟨z',b'⟩ := prefix_exists V z j
  have z₀ := ((h _).mp i).1
  have i' := (r _).mpr ⟨prefix_condition it z₀ o b',prefix_early b'⟩
  have j' := restrict_edge it o ((h _).mp f.1).1 z₀ u' b' g
  obtain ⟨_,n,k',_⟩ := it.projections.restrict _ hj _ _ z₀ b'
  obtain ⟨x₀,e₀⟩ := (r _).mp (cut_inside l r s _ (c.1 _ _ a).1)
  exact d z' e (y z' e i' ⟨j',x,a,k' _ x₀ e₀ t'⟩) z i u' n

end IU13B2.Dyadic.InternalTree.Rise
