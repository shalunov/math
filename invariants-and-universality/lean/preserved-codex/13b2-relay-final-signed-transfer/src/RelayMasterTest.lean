import RelayTestValue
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

theorem Reindex.has_cone [Countable V.obj] [Countable E.obj]
    (w : Reindex V P L k χ H A U f D forms)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    (h : LocalFilter V (V.app f Q) (V.app f L) U I) (v : Visible e G₀ I)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (pr : Bank13B2.Prefix V p a x)
    (z : V.app f x ∈ I) (W : Stock E)
    (b : targetList V A R L p B) (M : Presentation (tripleOrder W)) :
    ∃ y, coneTest E (e.j A) (e.j U) (e.j R) (e.j L) (e.j a) (e.j f) G₀ M.carrier M.edges (e.j B) y := by
  let J := pullLocal V A f I
  have i := local_view w.pick w.high s a₀ w.prod h v
  obtain ⟨_,t,c⟩ := w.top
  have j := i.joint_masters w.pick.2.2 (fun _ n => List.mem_append_left _ n)
    (fun _ n => List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ n)))) t c
  have y := (w.pick.1.cuts _ _ (w.basic.2.2.2.1 _ s.here a₀) s.right).1
  have x₀ := w.basic.2.2.2.2.2.1 _ _ _ p₀ a₀ pr
  have l : Classical.choose ciLastValid ∈ fragmentList ++ localSteps :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have d : ∀ φ ∈ asks (ciEntry 1 2 0), φ ∈ forms :=
    fun _ n => w.old _ (List.mem_append_right _ (List.mem_append_right _ n))
  have n : ∀ φ ∈ asks ciForkSet, φ ∈ forms :=
    fun _ u => w.old _ (List.mem_append_right _ (List.mem_append_left _ u))
  obtain ⟨X,P',Q',S',t',r,o,u,_,_,_,a',b',k'⟩ := j.2 W
  obtain ⟨_,i',k⟩ := i.starts m l d p₀ p₁ x₀ pr ⟨x₀,z⟩ o u a' b'
  obtain ⟨_,_,_,_,rfl,_⟩ := (a'.points _).mp i'
  obtain ⟨_,_,_,_,_,l',act⟩ := k' _ _ i'
  refine ⟨_,(cone_correct w.pick.1.c i.visible b M).mpr ⟨l'.2.2.2.1.1,?_⟩⟩
  intro F g' z'
  obtain ⟨hit,gen,_⟩ := act F g' z'
  have eq : exposed V A R a J e G₀ f F = exposed V A R a J e G₀ f (filtered E t' F) := by
    ext q
    constructor
    · rintro ⟨h₁,h₂,_,_,h₃,h₄,h₅,h₆,h₇,h₈⟩
      exact ⟨h₁,h₂,_,_,h₃,h₄,h₅,h₆,h₇,h₈,i.last_valid m l h₂ h₄ h₃ h₅ h₆ h₇ o u a'⟩
    rintro ⟨h₁,h₂,_,_,h₃,h₄,h₅,h₆,h₇,h₈,_⟩
    exact ⟨h₁,h₂,_,_,h₃,h₄,h₅,h₆,h₇,h₈⟩
  rw [eq]
  have base := j.1.2.2.1.1.toBasis
  have q : Classical.choose ciCompatible ∈ fragmentList ++ localSteps :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have y₀ : Hits V R L A (exposed V A R a J e G₀ f (filtered E t' F)) := by
    intro X x k
    obtain ⟨_,_,_,a,b,c,d,e,f,g,h⟩ := i.successor_hits m (List.mem_append_right _ List.mem_cons_self)
      (fun _ r => w.old _ (List.mem_append_left _ r)) w.basic.2.1 y base o u a' gen x k
    exact ⟨_,⟨a,k.1 _ d,_,_,c,b,f,e,g,h⟩,a,d⟩
  refine ⟨y₀,fun _ a _ b => i.active_compatible m q base o u a' gen a b,?_⟩
  rcases k with k|⟨_,a,b,r⟩
  · have eq' := i.exact_prefix n y y₀ (by
      rintro _ ⟨_,k,_,_,p₁,_,m₁,_,h₁,_⟩
      exact ⟨k,_,p₁,h₁,m₁⟩)
    exact (show p ∈ segment V _ Q from eq'.symm ▸ k.1).1.2.2
  exact ⟨p,⟨p₀,p₁,x,_,x₀,a,pr,b,⟨x₀,z⟩,r.symm ▸ hit⟩,(cut_order s.it.orderOn s.right).refl _ p₁⟩

end IU13B2.Dyadic.InternalTree.Loom
