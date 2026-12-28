import RisePairScreen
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

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


theorem mix_pair (sys : System V P L T D₀ φ₀ ψ₀)
    (p₀ : V.mem p P) (q₀ : V.mem q P) (u : CompatibleCuts V P L p q)
    (ha : V.mem a V.omegaTwo) (m : support V p a ∨ support V q a)
    (pr : Bank13B2.Prefix V q a b) :
    ∃ w, Both V T D₀ a p q b w := by
  have it := sys.iter
  obtain ⟨Q,E,N,D',s,r,ch,gr,sp⟩ := sys.cells _ ha
  have k := restricted_site sys.base s ha
  have b₀ := (k _).mpr ⟨prefix_condition it q₀ (ord_mem V.laws.omegaTwo_spec.1.1 ha) pr,
    prefix_early pr⟩
  obtain ⟨n,a₀⟩ := always_active sys ha k b₀
  have e : Restricted V L Q E := by
    intro p q
    constructor
    · intro rr
      obtain ⟨i,l'⟩ := r.2.1 _ _ rr
      exact ⟨i,l',(sys.base.2.2 _ _ ((k _).mp i).1 ((k _).mp l').1).mpr ((s.2.2 _ _ i l').mp rr)⟩
    rintro ⟨i,l',r⟩
    exact (s.2.2 _ _ i l').mpr ((sys.base.2.2 _ _ ((k _).mp i).1 ((k _).mp l').1).mp r)
  have law := local_rules sys.secondCode r sp gr
  obtain ⟨U,F,c,f,y⟩ := pair_screen it p₀ q₀ u ha m k e pr b₀
  have good (t) (h : V.mem t U) := (y _ h).1
  have ready : PatchReady V Q E N b U (Choices V T) F := by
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
  let M : Presentation (internalOrder (cut_order it.orderOn k)) := ⟨Q,E,fun _ => Iff.rfl,e⟩
  have wb : Belongs V E b w N := (IU11121.Extension.interpret_iff M (.mem 0 1) (push w (V.env N)) b₀).mpr
    ⟨w,⟨_,self b₀,act⟩,.same _ _⟩
  have bw := (sp.1 _ _).mpr ⟨b₀,wk,wb⟩
  have cmp (t) (m : V.mem t U) : Construction.Row V D₀ a t (V.ordered w (V.app F t)) :=
    (spec_test sp).mpr ⟨((e _ _).mp (c.1 _ m)).1,wk,((sp.1 _ _).mp (good _ m)).2.1,
      (z t _ m (f.2 _ m).2).1⟩
  have both (x) (h : ∀ t, V.mem t U → BelowSlot V D₀ a t (V.app F t) x) :
      BelowSlot V D₀ a b w x := by
    intro v xv
    refine .inr (at_front r sp sys.secondCode gr b₀ c ?_)
    intro t m
    rcases h t m _ xv with eq|d
    · rw [←eq]
      exact cmp _ m
    exact law.2.2 _ _ _ _ ((e _ _).mp (c.1 _ m)).1 (cmp t m) d
  exact ⟨_,bw,both _ (fun _ m => (y _ m).2.1),both _ (fun _ m => (y _ m).2.2)⟩

end IU13B2.Dyadic.InternalTree.Rise
