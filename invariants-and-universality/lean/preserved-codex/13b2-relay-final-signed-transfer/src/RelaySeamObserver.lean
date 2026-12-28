import RelaySeamExtract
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


def cutWire (V : ZFCModel.{0}) (B Z a n j : V.obj) :=
  ∀ p, V.mem p B → ∀ q, V.mem q B → Wire V Z a n p q →
    early V q a ∧ ∀ u, V.mem u B → Bank13B2.Prefix V p j u → Wire V Z a n u q

def quickRead (V : ZFCModel.{0}) (B Z J : V.obj) :=
  ∀ a, V.mem a J → ∀ n, V.mem n V.omega → cutWire V B Z a n (V.succ a)

theorem ciCutWire (B Z a n j : Nat) :
    codesIn (fun V _ r => cutWire V (r B) (r Z) (r a) (r n) (r j)) :=
  ciBall B (ciBall (B+1) (ciImp (ciFeed (Z+2) (a+2) (n+2) 1 0)
    (ciAnd (ciShortSupport 0 (a+2)) (ciBall (B+2) (ciImp (ciPrefix 2 (j+3) 0)
      (ciFeed (Z+3) (a+3) (n+3) 0 1))))))

theorem watchedEarly {ζ : Formula} {Γ : V.obj}
    (b : Watcher V ζ π Γ P Z) (k : PriorSignals V ζ Γ Q L) (c : Cut V P J Q)
    (j : V.mem J V.omegaTwo) : quickRead V Q Z J := by
  obtain ⟨X,Y,h,w,f⟩ := b
  rintro a v n m p i q l ⟨_,_,rfl,rfl,u⟩
  have e := (product_entry h a n).mpr ⟨V.laws.omegaTwo_spec.1.1.1 _ j _ v,m⟩
  have d := ((c _).mp l).1
  have t := (product_entry w p q).mpr ⟨((c _).mp i).1,d⟩
  obtain ⟨_,_,_,_,x,z,t₀,t₁,y,y₀,y₁,y₂⟩ := (f.2 _ _ e t).mp u
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t₁
  refine ⟨(k _ _ _ _ _ i y y₂).2.1,?_⟩
  intro r h₀ e₀
  have z₀ := (product_entry w r q).mpr ⟨((c _).mp h₀).1,d⟩
  exact ⟨_,_,rfl,rfl,(f.2 _ _ e z₀).mpr ⟨a,n,r,q,x,z,rfl,rfl,
    (restrict_pair e₀ _ _).mpr ⟨y,(V.mem_succ _ _).mpr (.inr rfl)⟩,y₀,y₁,y₂⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
