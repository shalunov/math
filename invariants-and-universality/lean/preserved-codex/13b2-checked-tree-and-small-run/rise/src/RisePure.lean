import RiseGlue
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

theorem patch_successor (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P (V.succ a) R) (e : Restricted V L Q E)
    (r : Presented V Q E) (ch : Chosen V φ₀ Q E V.omega V.empty N)
    (gr : Chosen V ψ₀ Q E V.omega V.empty D') (sp : Spec V Q E a N D' T D₀)
    (u : Lift V Q R L a A) (i : V.mem p R) (j : V.mem p A) (l₀ : Bank13B2.Prefix V p a x)
    (b₀ : Reading.Master V Q L A b) (bx : V.atPair L b x)
    (a₀ : V.atPair T b (V.ordered a n)) :
    ∃ q w, V.atPair L q p ∧ Bank13B2.Prefix V q a b ∧ V.atPair q a w ∧ Reading.Master V R L A q := by
  have it := sys.iter
  have law := local_rules sys.secondCode r sp gr
  obtain ⟨ip,ep⟩ := (k _).mp i
  have x₀ := (l _).mpr ⟨prefix_condition it ip (ord_mem V.laws.omegaTwo_spec.1.1 ha) l₀,
    prefix_early l₀⟩
  obtain ⟨U,B,F,c,f,y⟩ := front (cut_order it.orderOn l) e u i j l₀ b₀ x₀ bx
  have good (t) (m : V.mem t U) : Construction.Row V T a t (V.app F t) := by
    obtain ⟨_,_,pr,v,d⟩ := y t m
    exact last_row it ((k _).mp d.1).1 pr v
  have ready : PatchReady V Q E N b U B F := by
    refine ⟨b₀.1,⟨n,((sp.1 _ _).mp a₀).2.2⟩,c,f,?_⟩
    intro t z h m
    rw [←map_at f m]
    exact ((sp.1 _ _).mp (good t h)).2.2
  obtain ⟨α,H,o,h,b',_⟩ := ch
  have g := gr
  obtain ⟨_,_,_,_,w₀,_⟩ := g
  obtain ⟨w,act,z⟩ := patch_law V sys.firstCode sys.secondCode _ _ r _ _ _ _ _ o h b' w₀
    _ _ _ _ ready
  have wk := kid.mpr (child_mem act)
  let M : Presentation (internalOrder (cut_order it.orderOn l)) := ⟨Q,E,fun _ => Iff.rfl,e⟩
  have wb : Belongs V E b w N := (interpret_iff M (.mem 0 1) (push w (V.env N)) b₀.1).mpr
    ⟨w,⟨_,self b₀.1,act⟩,.same _ _⟩
  have bw := (sp.1 _ _).mpr ⟨b₀.1,wk,wb⟩
  have cmp (t) (m : V.mem t U) : Construction.Row V D₀ a t (V.ordered w (V.app F t)) :=
    (spec_test sp).mpr ⟨((e _ _).mp (c.1 _ m)).1,wk,((sp.1 _ _).mp (good _ m)).2.1,
      (z t _ m (f.2 _ m).2).1⟩
  obtain ⟨p₀,p₁⟩ := (l _).mp b₀.1
  obtain ⟨q,q₀,q₁,pr,qw⟩ := append_value it ha p₀ p₁ bw
  refine ⟨_,_,?_,pr,qw,glue it ha l k e law c b₀.1 ((k _).mpr ⟨q₀,q₁⟩) pr qw ?_⟩
  · apply append_below it ha ip ep q₀ l₀ pr bx
    intro v pv
    refine ⟨w,qw,.inr (at_front r sp sys.secondCode gr b₀.1 c ?_)⟩
    intro t m
    obtain ⟨d,dp,d₀,d₁,d₂⟩ := y t m
    have edge := last_edge it ip ((k _).mp d₂.1).1 dp d₀ pv d₁
    rcases edge with eq|n'
    · rw [←eq]
      exact cmp t m
    exact law.2.2 _ _ _ _ ((e _ _).mp (c.1 _ m)).1 (cmp t m) n'
  intro t m
  obtain ⟨d,_,d₀,d₁,d₂⟩ := y t m
  exact ⟨_,_,d₂,d₀,d₁,cmp t m⟩

end IU13B2.Dyadic.InternalTree.Rise
