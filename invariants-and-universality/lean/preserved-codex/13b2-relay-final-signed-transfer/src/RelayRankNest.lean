import RelayProbeWorld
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

theorem stage_transitive (p : RankStage V a X) : V.isTrans X := by
  intro x m y n
  obtain ⟨D,R,i,f,T,d,i₀,r,k,q⟩ := (p x).mp m
  have j : V.mem x T := (map_at k.1 q) ▸ (k.1.2 _ i₀).1
  obtain ⟨u,h,l⟩ := k.2.1 y (k.2.2.1 x j _ n)
  exact (p y).mpr ⟨D,R,u,f,T,d,h,r,k,l⟩

theorem stage_increase (p : RankStage V a X) (q : RankStage V b Y) (h : V.sub a b) : V.sub X Y := by
  intro x m
  obtain ⟨D,R,i,f,T,d,t⟩ := (p x).mp m
  exact (q x).mpr ⟨D,R,i,f,T,fun z u => h _ (d _ u),t⟩

def bankLevel (V : ZFCModel.{0}) (X : V.obj) := ∃ a, V.Ordinal a ∧ RankStage V a X

theorem dBankLevel (V : ZFCModel.{0}) (X : Nat) : V.D (fun s => bankLevel V (s X)) := by
  unfold bankLevel
  apply D.some
  exact (dRankOrdinal V 0).both (dRankStage V 0 (X+1))

theorem bankLevel.transitive (p : bankLevel V X) : V.isTrans X :=
  stage_transitive p.choose_spec.2

theorem bankLevel.compare (p : bankLevel V X) (q : bankLevel V Y) : V.sub X Y ∨ V.sub Y X := by
  obtain ⟨a,o,r⟩ := p
  obtain ⟨b,k,s⟩ := q
  exact (ord_compare o k).elim (fun e => .inr (stage_increase s r e))
    (fun e => .inl (stage_increase r s (k.1 _ e)))

theorem bank_above (V : ZFCModel.{0}) (X : V.obj) : ∃ Y, bankLevel V Y ∧ V.sub X Y := by
  obtain ⟨a,o,r⟩ := stage_member_some_ordinal (ground_transitive_cover V) X
  obtain ⟨Y,w,_⟩ := rank_stage_exists V a
  exact ⟨Y,⟨a,o,w⟩,stage_transitive w _ ((w X).mpr r)⟩

end IU13B2.Dyadic.InternalTree.Loom
