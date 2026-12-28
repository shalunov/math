import RelayLevelFresh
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

theorem fresh_reads [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (m : V.mem x V.omegaTwo) (d : Cut V P x Q)
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) G) :
    ∃ W, DyadicTables T D₀ x (Cross.graph (cut_order sys.iter.orderOn d)) b W := by
  obtain ⟨I,g,rfl⟩ := extend_cut sys.iter m d b
  obtain ⟨R,r⟩ := cut_exists V P (V.succ x)
  obtain ⟨s,_,_,_,_,h⟩ := mount sys m d r
  obtain ⟨W⟩ := stock_exists (s.world g)
  exact ⟨W,(h.evaluated g W).choose_spec.2.2.1⟩

theorem fresh_observes [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (h : finalOrLess V i) (c : Cut V P i X) (d : Cut V P x Q) (l : V.mem x i)
    (b : Generic (internalOrder (cut_order sys.iter.orderOn c)) G)
    (k : Visible e G₀ G) (t : Generic (internalOrder (cut_order sys.iter.orderOn d)) (segment V G Q)) :
    ∃ W, OpenValues e G₀ x (Cross.graph (cut_order sys.iter.orderOn d)) t W := by
  obtain ⟨I,g,rfl⟩ := extend_level sys.iter h c b
  revert t
  rw [segment_under c d (h.ord.1 _ l) I]
  intro t
  obtain ⟨R,r⟩ := cut_exists V P (V.succ x)
  obtain ⟨s,_,_,_,_,a⟩ := mount sys (h.sub _ l) d r
  obtain ⟨W⟩ := stock_exists (s.world g)
  exact ⟨W,open_initial s g W (a.evaluated g W).choose_spec.2.2.1 c h.ord l k⟩

end IU13B2.Dyadic.InternalTree.Loom
