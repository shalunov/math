import RelayAlignEntry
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

theorem boundedRows.widen (u : boundedRows V A X N) (s : V.sub X Y) :
    boundedRows V A Y N := by
  intro z h
  obtain ⟨_,_,l,j,rfl⟩ := u _ h
  exact ⟨_,_,l,s _ j,rfl⟩

theorem RowBoard.earlier [Countable V.obj] (b : RowBoard V Y L A₁ I)
    (it : Iteration V P L T D₀) (j : V.mem J V.omegaTwo) (r : Cut V P J Y)
    (s : V.sub A A₁) (n : V.mem N A₁) (k : V.mem K A₁)
    (v : boundedRows V A Y N) (w : boundedRows V A Y K) (i : p ∈ I)
    (h : necessary V P L p (agrees V Q N K)) :
    agrees V Q N K I := by
  apply b.agreement s n k v w i
  intro G g l
  obtain ⟨p₀,p₁⟩ := (r _).mp (b.localG.inside _ i).2
  obtain ⟨G',g',rfl,p'⟩ := lift_given it j r (show Generic (internalOrder (cut_order it.orderOn r)) G from g) p₀ (earlier_prefix it p₀ p₁) l
  unfold agrees
  rw [v.cut,w.cut]
  exact h _ G' g' p'

theorem Reindex.row_visible [Countable V.obj]
    {forms' : List Formula} {k' χ' H' D' : V.obj}
    (w : Reindex V P L k χ H A U f D forms)
    (w' : Reindex V P L k' χ' H' A₁ U₀ f₀ D' forms')
    (it : Iteration V P L T D₀)
    (z : V.mem U A₁) (j : V.mem J A₁) (c : Cut V P J Y)
    (n : namesRows V A f Y K τ) (t : V.mem τ A₁)
    (g : LocalFilter V Y L A₁ I) (v : Visible e G₀ (ownFilter V A₁ f₀ I)) :
    Visible e (localValue e G₀ f₀ τ) (ownFilter V A f (projectedHit V K I)) := by
  obtain ⟨y,_,l,b⟩ := w'.pick.1.cuts _ _ j c
  have d := w'.cut_slice c it.orderOn (b.showOrder (cut_order it.orderOn c)) y l g
  have u := w.pick.1.c
  have a := w'.pick.1.c
  exact d.row_value v w'.prod w'.pick.2.1 y t n u.maps.1 (a.hull.elements _ z u.count)
    (matched_universe a z u.transitive u.count).2

end IU13B2.Dyadic.InternalTree.Loom
