import RelayLocalOut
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

variable {F' B' : E.obj}

theorem twinValues.reverse (s : twinValues V F B x z v w) :
    twinValues V B F z x w v := fun y => (s y).symm

theorem twin_visible (e : Inclusion V E) (m : Visible e F' G) (n : Visible e B' I)
    (c : Cut V X x Q) (d : Cut V Y z R)
    (i : ∀ p ∈ G, V.mem p X) (j : ∀ p ∈ I, V.mem p Y)
    (M' : Presentation O') (b : Generic O' (segment V I R))
    (u : ∃ A, Visible (checkInclusion M' b) A (segment V G Q) ∧
      interpret (extension M' b) A ((checkInclusion M' b).j v) = b.name w) :
    twinValues E F' B' (e.j x) (e.j z) (e.j v) (e.j w) := by
  obtain ⟨A,u,t⟩ := u
  obtain ⟨H,k⟩ := visible_segment n R
  obtain ⟨l,r,h,_⟩ := embed_extension M' b k
  have q : Visible e (l.j A) (segment V G Q) := by
    intro y
    refine (l.members _ _).trans ?_
    constructor
    · rintro ⟨a,b₀,rfl⟩
      obtain ⟨p,p₀,rfl⟩ := (u a).mp b₀
      exact ⟨p,p₀,(h p).symm⟩
    rintro ⟨p,p₀,rfl⟩
    exact ⟨_,(u _).mpr ⟨_,p₀,rfl⟩,h _⟩
  have val : interpret E (l.j A) (e.j v) = interpret E H (e.j w) :=
    (congrArg (interpret E (l.j A)) (h v).symm).trans
      ((interpret_lift l _ _).symm.trans ((congrArg l.j t).trans (r _)))
  intro y
  rw [readsBefore.only (visible_cut e m q i c),readsBefore.only (visible_cut e n k j d),val]

theorem twin_old (e : Inclusion V E) (m : Visible e F' G) (n : Visible e B' I)
    (c : Cut V X x Q) (d : Cut V Y z R)
    (i : ∀ p ∈ G, V.mem p X) (j : ∀ p ∈ I, V.mem p Y)
    (M' : Presentation O') (b : Generic O' (segment V I R))
    {H : (extension M' b).obj} (u : Visible (checkInclusion M' b) H (segment V G Q))
    (s : twinValues E F' B' (e.j x) (e.j z) (e.j v) (e.j w)) :
    interpret (extension M' b) H ((checkInclusion M' b).j v) = b.name w := by
  obtain ⟨H₀,k⟩ := visible_segment n R
  obtain ⟨l,r,h,_⟩ := embed_extension M' b k
  have q : Visible e (l.j H) (segment V G Q) := by
    intro y
    refine (l.members _ _).trans ?_
    constructor
    · rintro ⟨a,b₀,rfl⟩
      obtain ⟨p,p₀,rfl⟩ := (u a).mp b₀
      exact ⟨p,p₀,(h p).symm⟩
    rintro ⟨p,p₀,rfl⟩
    exact ⟨_,(u _).mpr ⟨_,p₀,rfl⟩,h _⟩
  apply l.inj
  rw [interpret_lift,h,r]
  exact (readsBefore.only (visible_cut e m q i c)).mp ((s _).mpr
    ((readsBefore.only (visible_cut e n k j d)).mpr rfl))

end IU13B2.Dyadic.InternalTree.Loom
