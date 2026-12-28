import TreeLaws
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

theorem eq_pre (l : Bank13B2.Prefix V p x y) (m : Bank13B2.Prefix V p x z) : y = z :=
  V.laws.ext _ _ fun t => (l t).trans (m t).symm

theorem combine (j : Describes Graph ψ₀) (o : V.Ordinal a)
    (f : Run V φ₀ ψ₀ V.omegaTwo V.omega V.empty a T D₀)
    (hp : On V V.omegaTwo V.omega a T p) (hq : On V V.omegaTwo V.omega a T q)
    (l : below V D₀ p q) (m : V.mem x a)
    (i : extendsAt V D₀ p x u v) (k : extendsAt V D₀ q x v w) :
    extendsAt V D₀ p x u w := by
  rcases k with rfl|⟨s,b,d⟩
  · exact i
  obtain ⟨r,e⟩ := prefix_exists V p x
  obtain ⟨X,Y,t,c⟩ := cell_rules j (f x m)
  have h := (t.1 _).mpr (shorten_on hp m o e)
  have g := (t.1 _).mpr (shorten_on hq m o b)
  have z := (t.2.2 _ _ h g).mpr (both_prefixes (ord_mem o m) e b l)
  have y := c.2.1 _ _ _ _ g h z d
  refine .inr ⟨r,e,?_⟩
  rcases i with rfl|⟨r',e',d'⟩
  · exact y
  obtain rfl := eq_pre e e'
  exact c.2.2 _ _ _ _ h d' y

theorem site_order (j : Describes Graph ψ₀) (o : V.Ordinal a)
    (f : Run V φ₀ ψ₀ V.omegaTwo V.omega V.empty a T D₀)
    (s : Site V V.omegaTwo V.omega a T D₀ P E) : Presented V P E := by
  have ok (p q) (h : V.atPair E p q) : V.mem p P ∧ V.mem q P := by
    obtain ⟨_,_,i,l,t⟩ := s.2.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    exact ⟨i,l⟩
  refine ⟨fun p h => (s.2.2 _ _ h h).mpr (fun _ _ d => ⟨_,d,.inl rfl⟩),ok,?_⟩
  intro p q r l m
  obtain ⟨hp,hq⟩ := ok _ _ l
  have hr := (ok _ _ m).2
  have i := (s.2.2 _ _ hp hq).mp l
  apply (s.2.2 _ _ hp hr).mpr
  intro x w d
  obtain ⟨_,v,b⟩ := (s.2.2 _ _ hq hr).mp m _ _ d
  obtain ⟨_,u,c⟩ := i _ _ v
  exact ⟨_,u,combine j o f ((s.1 _).mp hp) ((s.1 _).mp hq)
    i (((s.1 _).mp hr).2.2.2.1 _ ⟨_,d⟩) c b⟩

theorem rel_eq (s : Site V Ω o a T D₀ P E) (p q : V.obj) (hp : V.mem p P) (hq : V.mem q P) :
    V.atPair E p q ↔ below V D₀ p q := s.2.2 p q hp hq
end Construction

end IU13B2.Dyadic.InternalTree
