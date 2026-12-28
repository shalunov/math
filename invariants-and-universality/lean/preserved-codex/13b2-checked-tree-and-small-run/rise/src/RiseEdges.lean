import RiseFront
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

theorem last_row (it : Iteration V P L T D₀) (i : V.mem p P)
    (pr : Bank13B2.Prefix V p a x) (r : V.atPair p a w) : Construction.Row V T a x w := by
  obtain ⟨y,_,e,rfl,t⟩ := ((it.conditions _).mp i).2 _ _ r
  exact equal_prefix e pr ▸ t

theorem last_edge (it : Iteration V P L T D₀) (i : V.mem p P) (j : V.mem q P)
    (l : V.atPair L q p) (pr : Bank13B2.Prefix V q a x) (r : V.atPair p a w)
    (s : V.atPair q a v) : v = w ∨ Construction.Row V D₀ a x (V.ordered v w) := by
  obtain ⟨y,m,d⟩ := (it.order _ _ j i).mp l _ _ r
  obtain rfl := ((it.conditions _).mp j).1.2.1 _ _ _ s m
  rcases d with k|⟨_,h,k⟩
  · exact .inl k
  exact .inr (equal_prefix h pr ▸ k)

theorem at_front (r : Presented V Q E) (sp : Spec V Q E a N D' T D₀)
    (j : Describes SyntaxAll.Graph ψ₀) (d : Chosen V ψ₀ Q E V.omega V.empty D')
    (i : V.mem b Q) (s : Screen V Q E b U)
    (all : ∀ t, V.mem t U → Construction.Row V D₀ a t (V.ordered v w)) :
    Construction.Row V D₀ a b (V.ordered v w) := by
  obtain ⟨t,m,_⟩ := s.2.2 _ (r.1 _ i)
  obtain ⟨_,k,l,_⟩ := (spec_test sp).mp (all _ m)
  refine (spec_test sp).mpr ⟨i,k,l,?_⟩
  obtain ⟨O,M,rfl,rfl⟩ := SyntaxAll.realize r
  apply (interpret_iff M _ _ ((M.valid _).mp i)).mpr
  intro x xb f
  obtain ⟨y,c,p,z,px,py⟩ := s.2.2 _ ((M.edge _ _).mpr xb)
  have h := (r.2.1 _ _ py).2
  have e := (local_rules j r sp d).2.1 _ _ _ _ h z py (all y c)
  have a₀ := (M.edge _ _).mp px
  have u := (interpret_iff M _ _ a₀.1).mp ((spec_test sp).mp e).2.2.2
  obtain ⟨_,_,no⟩ := u p (self a₀.1) (IU11121.Forcing.monotone _ _ _ f a₀)
  exact False.elim no

theorem append_le (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (i : V.mem p P) (e : early V p (V.succ a)) (j : V.mem q P)
    (pr : Bank13B2.Prefix V p a x) (qr : Bank13B2.Prefix V q a y) (yx : V.atPair L y x)
    (pw : V.atPair p a w) (qv : V.atPair q a v)
    (cmp : v = w ∨ Construction.Row V D₀ a y (V.ordered v w)) : V.atPair L q p := by
  apply append_below it ha i e j pr qr yx
  intro z m
  obtain rfl := ((it.conditions _).mp i).1.2.1 _ _ _ pw m
  exact ⟨v,qv,cmp⟩

end IU13B2.Dyadic.InternalTree.Rise
