import RelayLedgerCoherence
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

def entered (V : ZFCModel.{0}) (X B f J p : V.obj) :=
  ∃ i F, V.mem i J ∧ V.sub F X ∧ followsTo V X B f F i ∧ early V p i ∧ V.mem p F

theorem entered_fo (X B f J p : Nat) :
    Uniform (fun V s => entered V (s X) (s B) (s f) (s J) (s p)) := by
  unfold entered early support
  repeat first | apply followsTo_fo | apply exF | apply con | apply memF | apply subF | apply allF | apply SyntaxAll.entryF | apply toF

theorem ledger (d : V.Ordinal i) (X B f : V.obj) :
    ∃ F, V.sub F X ∧ followsTo V X B f F i := by
  obtain ⟨F,r⟩ := V.cut X (push X (push B (push f (V.env (V.succ i)))))
    (fun s => entered V (s 1) (s 2) (s 3) (s 4) (s 0)) ⟨_,(entered_fo 1 2 3 4 0).choose_spec V⟩
  change ∀ p, V.mem p F ↔ V.mem p X ∧ entered V X B f (V.succ i) p at r
  have u : V.sub F X := fun _ l => ((r _).mp l).1
  obtain ⟨H,h⟩ := V.cut X (push B (push f (V.env F)))
    (fun s => tracks V (s 1) (s 2) (s 3) (s 0)) ⟨_,(tracks_fo 1 2 3 0).choose_spec V⟩
  change ∀ p, V.mem p H ↔ V.mem p X ∧ tracks V B f F p at h
  have v : V.sub H X := fun _ l => ((h _).mp l).1
  refine ⟨F,u,first_gap d (push X (push B (push f (V.env F))))
    (fun s => followsTo V (s 1) (s 2) (s 3) (s 4) (s 0))
    ⟨_,(followsTo_fo 1 2 3 4 0).choose_spec V⟩ ?_ i ((V.mem_succ _ _).mpr (.inr rfl))⟩
  intro a m back
  have agree (x) (l : V.mem x a) : agreesTo V F H x := by
    intro p k
    by_cases b : V.mem p X
    · exact (back x l p b k).trans ((h _).trans (and_iff_right b)).symm
    exact ⟨fun q => (b (u _ q)).elim,fun q => (b (v _ q)).elim⟩
  have hn : followsTo V X B f H a := fun p t e =>
    ((h p).trans (and_iff_right t)).trans (tracks_local e agree)
  intro p q l
  change V.mem p F ↔ tracks V B f F p
  refine Iff.trans ?_ ((h p).trans (and_iff_right q))
  constructor
  · intro k
    obtain ⟨_,j,Y,b,s,w,o,r₀⟩ := (r _).mp k
    exact (followsTo.overlap d b m s v w hn o l).mp r₀
  exact fun k => (r p).mpr ⟨q,a,H,m,v,hn,l,k⟩

end IU13B2.Dyadic.InternalTree.Loom
