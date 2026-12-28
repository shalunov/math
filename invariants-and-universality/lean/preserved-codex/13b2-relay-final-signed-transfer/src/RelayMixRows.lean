import RelayChooseStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem patch_rows [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (b₀ : V.mem b Q)
    {C : V.obj → V.obj → Prop} (h : ∀ K, Rise.Restricted V L Q K →
    ∃ Z l, Screen V Q K b Z ∧ V.Map l Z (Rise.Choices V T) ∧
      ∀ t, V.mem t Z → Construction.Row V T a t (V.app l t) ∧ C t (V.app l t)) :
    ∃ i, Construction.Row V T a b i ∧
    ∀ {I}, ∀ g : Generic (internalOrder (cut_order s.it.orderOn s.left)) I, b ∈ I →
      ∃ t ∈ I, ∃ z, g.name i = g.name z ∧ C t z := by
  obtain ⟨X,K,N,J,x,r,ch,_,sp⟩ := sys.cells _ s.here
  have f := restricted_site sys.base x s.here
  have eq := V.laws.ext X Q fun p => (f p).trans (s.left p).symm
  subst X
  have e : Rise.Restricted V L Q K := by
    intro p q
    constructor
    · intro y
      obtain ⟨i,l'⟩ := r.2.1 _ _ y
      exact ⟨i,l',(sys.base.2.2 _ _ ((s.left _).mp i).1 ((s.left _).mp l').1).mpr
        ((x.2.2 _ _ i l').mp y)⟩
    rintro ⟨i,l',y⟩
    exact (x.2.2 _ _ i l').mpr
      ((sys.base.2.2 _ _ ((s.left _).mp i).1 ((s.left _).mp l').1).mp y)
  let M : Presentation (internalOrder (cut_order s.it.orderOn s.left)) := ⟨Q,K,fun _ => Iff.rfl,e⟩
  obtain ⟨U,F,u,m,k⟩ := h K e
  obtain ⟨n,w⟩ := always_active sys s.here s.left b₀
  obtain ⟨_,_,o,t,y,_⟩ := ch
  obtain ⟨z,a',v⟩ := uniform_child M sys.firstCode o t y ((sp.1 _ _).mp w).2.2 b₀
    u m (fun _ l => ((sp.1 _ _).mp (k _ l).1).2.2)
  have wb : Belongs V K b z N := (IU11121.Extension.interpret_iff M (.mem 0 1) (push z (V.env N)) b₀).mpr
    ⟨z,⟨_,self b₀,a'⟩,.same _ _⟩
  refine ⟨z,(sp.1 _ _).mpr ⟨b₀,kid.mpr (child_mem a'),wb⟩,?_⟩
  intro I g j
  obtain ⟨r,r₀,r₁⟩ := Rise.selected M g j u
  exact ⟨_,r₀,_,v r r₁ g r₀,(k _ r₁).2⟩

theorem step_return {d : Cross.Stage V P L T D₀ X Y a}
    {N' K' J' C' : V.obj} (o : Mounted d N' K' J' C')
    (g : Generic (internalOrder d.it.orderOn) G)
    (q₀ : V.mem q Y) (h : Bank13B2.Prefix V q a b)
    (l : V.atPair q a i) (j : q ∈ G)
    (t₀ : t ∈ segment V G X) (p₀ : V.mem p Y) (h' : Bank13B2.Prefix V p a t)
    (l' : V.atPair p a z) (eq : (d.before g).name i = (d.before g).name z) : p ∈ G := by
  obtain ⟨W⟩ := stock_exists (d.world g)
  obtain ⟨_,_,_,_,link,_⟩ := o.evaluated g W
  obtain ⟨_,r⟩ := (link _ _ q₀ h).mp ⟨j,q₀⟩
  refine ((link _ _ p₀ h').mpr ⟨t₀,?_⟩).1
  intro w y
  rw [← Rise.functional d p₀ l' y,← eq]
  exact r i l

end IU13B2.Dyadic.InternalTree.Loom
