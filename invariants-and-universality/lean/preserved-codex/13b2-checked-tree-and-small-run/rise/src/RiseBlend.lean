import RiseTraceEdge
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

theorem blend (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (e : Restricted V L Q E)
    (r : Presented V Q E) (ch : Chosen V φ₀ Q E V.omega V.empty N)
    (gr : Chosen V ψ₀ Q E V.omega V.empty D') (sp : Spec V Q E a N D' T D₀)
    (b₀ : V.mem b Q) (c : Screen V Q E b U) (f : V.Map F U B)
    (good : ∀ t, V.mem t U → Construction.Row V T a t (V.app F t)) :
    ∃ w, Construction.Row V T a b w ∧
      ∀ t, V.mem t U → Construction.Row V D₀ a t (V.ordered w (V.app F t)) := by
  obtain ⟨n,a₀⟩ := always_active sys ha l b₀
  have it := sys.iter
  have ready : PatchReady V Q E N b U B F := by
    refine ⟨b₀,⟨n,((sp.1 _ _).mp a₀).2.2⟩,c,f,?_⟩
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
  have wb : Belongs V E b w N := (interpret_iff M (.mem 0 1) (push w (V.env N)) b₀).mpr
    ⟨w,⟨_,self b₀,act⟩,.same _ _⟩
  have bw := (sp.1 _ _).mpr ⟨b₀,wk,wb⟩
  have cmp (t) (m : V.mem t U) : Construction.Row V D₀ a t (V.ordered w (V.app F t)) :=
    (spec_test sp).mpr ⟨((e _ _).mp (c.1 _ m)).1,wk,((sp.1 _ _).mp (good _ m)).2.1,
      (z t _ m (f.2 _ m).2).1⟩
  exact ⟨w,bw,cmp⟩

theorem tracked_successor (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P (V.succ a) R) (e : Restricted V L Q E)
    (r : Presented V Q E) (ch : Chosen V φ₀ Q E V.omega V.empty N)
    (gr : Chosen V ψ₀ Q E V.omega V.empty D') (sp : Spec V Q E a N D' T D₀)
    (cp : Reading.ClosedPrefixes V A) (sa : V.mem (V.succ a) A) (u : Lift V Q R L a A)
    (m : Reading.Master V Q L A b) (j : Front V P Q L A a b F) :
    ∃ q, Reading.Master V R L A q ∧ Bank13B2.Prefix V q a b ∧ Tracks V R L (V.succ a) q F := by
  have it := sys.iter
  have law := local_rules sys.secondCode r sp gr
  obtain ⟨U,B,f,c,f₀,y⟩ := batch_last sys ha l k e cp sa u m j
  obtain ⟨w,bw,cmp⟩ := blend sys ha l e r ch gr sp m.1 c f₀ (by
    intro t n
    obtain ⟨_,_,_,_,_,_,_,_,pr,v,d⟩ := y t n
    exact last_row it ((k _).mp d.1).1 pr v)
  obtain ⟨p₀,p₁⟩ := (l _).mp m.1
  obtain ⟨q,q₀,q₁,pr,qw⟩ := append_value it ha p₀ p₁ bw
  refine ⟨_,glue it ha l k e law c m.1 ((k _).mpr ⟨q₀,q₁⟩) pr qw ?_,pr,?_⟩
  · intro t n
    obtain ⟨_,_,_,_,_,_,_,_,v₀,v₁,v₂⟩ := y t n
    exact ⟨_,_,v₂,v₀,v₁,cmp t n⟩
  intro t d td s h sq st
  obtain ⟨t₀,_,d₀,_,x,dx,tx⟩ := j.1 _ _ td
  obtain ⟨p,dp⟩ := prefix_exists V d (V.succ a)
  obtain ⟨z,sz⟩ := prefix_exists V s a
  have oa := ord_mem V.laws.omegaTwo_spec.1.1 ha
  have x₀ := prefix_condition it d₀ oa dx
  have xp := (Bank13B2.shorten dp (fun _ m => (V.mem_succ _ _).mpr (.inl m))).mpr dx
  have ps := prefix_condition it d₀ (ord_mem V.laws.omegaTwo_spec.1.1 (next_coord ha)) dp
  have s₀ := ((k _).mp h).1
  obtain ⟨v,sv,_⟩ := (it.order _ _ s₀ q₀).mp sq _ _ qw
  obtain ⟨z₀,_,restr,_⟩ := it.projections.restrict a ha s z s₀ sz
  have z₁ := (l _).mpr ⟨z₀,prefix_early sz⟩
  have ta := (l _).mp t₀
  have zt := restr _ ta.1 ta.2 st
  have zx := it.transitive _ _ _ z₀ ta.1 x₀ zt tx
  refine ⟨p,dp,append_below it ha ps (prefix_early dp) s₀ xp sz zx ?_⟩
  intro v' pv'
  have g := track_edge it ha k e r law sp m.1 j c (fun _ n => ⟨_,y _ n,cmp _ n⟩) td z₁ zt
    ((restrict_pair dp _ _).mp pv').1
  refine ⟨_,sv,.inr ?_⟩
  rcases last_edge it q₀ s₀ sq sz qw sv with eq|h'
  · exact eq.symm ▸ g
  exact law.2.2 _ _ _ _ z₁ h' g

end IU13B2.Dyadic.InternalTree.Rise
