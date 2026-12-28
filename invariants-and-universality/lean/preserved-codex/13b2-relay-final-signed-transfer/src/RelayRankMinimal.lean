import RelayRankStages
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

variable {Λ : V.obj → V.obj → Prop}

def firstArrival (V : ZFCModel.{0}) (Λ : V.obj → V.obj → Prop) (S o z n X : V.obj) :=
  arrived V Λ S o z n X ∧ ∀ Y, arrived V Λ S o z n Y → V.sub X Y

theorem first_def (w : stepCoded V Λ) (S o z i X : Nat) :
    V.D (fun s => firstArrival V Λ (s S) (s o) (s z) (s i) (s X)) := by
  unfold firstArrival
  apply D.both (arrived_def w S o z i X)
  apply D.every
  exact (arrived_def w (S+1) (o+1) (z+1) (i+1) 0).imp (D.sub V (X+1) 0)

theorem first_arrival (w : stepCoded V Λ) (p : arrived V Λ S V.omega V.empty n X) :
    ∃! Y, firstArrival V Λ S V.omega V.empty n Y := by
  obtain ⟨a,o,k⟩ := p.bank
  obtain ⟨U,h⟩ := V.cut (V.succ a) (push S (push V.omega (push V.empty (V.env n))))
    (fun s => ∃ Y, RankStage V (s 0) Y ∧ arrived V Λ (s 1) (s 2) (s 3) (s 4) Y)
    (by apply D.some; exact (dRankStage V 1 0).both (arrived_def w 2 3 4 5 0))
  change ∀ i, V.mem i U ↔ V.mem i (V.succ a) ∧ ∃ Y, RankStage V i Y ∧
    arrived V Λ S V.omega V.empty n Y at h
  obtain ⟨i,m,l⟩ := V.laws.foundation U (nonempty_set ((h a).mpr
    ⟨(V.mem_succ _ _).mpr (.inr rfl),X,k,p⟩))
  obtain ⟨b,Y,t,q⟩ := (h i).mp m
  have r : V.Ordinal i := ((V.mem_succ _ _).mp b).elim (ord_mem o) (fun d => d ▸ o)
  have min' (Z) (u : arrived V Λ S V.omega V.empty n Z) : V.sub Y Z := by
    obtain ⟨j,v,z⟩ := u.bank
    rcases ord_compare v r with d|e
    · exact stage_increase t z d
    have n₀ : V.mem j a := ((V.mem_succ _ _).mp b).elim
      (fun b₀ => o.1 _ b₀ _ e) (fun b₀ => b₀ ▸ e)
    exact (l _ e ((h _).mpr ⟨(V.mem_succ _ _).mpr (.inl n₀),Z,z,u⟩)).elim
  exact ⟨Y,⟨q,min'⟩,fun Z g => V.laws.ext _ _ fun _ => ⟨g.2 _ q _,min' Z g.1 _⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
