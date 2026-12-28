import RelayHeightRoster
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

theorem continuous_piece_event (d : ContinuousCover V r g H) (m : V.mem j V.omega) :
    Event V (Piece V V.omega (C V) r j) := by
  obtain ⟨O,p⟩ := V.cut (C V) (push V.omega (push (C V) (push r (V.env j))))
    (fun s => ¬ Piece V (s 1) (s 2) (s 3) (s 4) (s 0)) (by apply D.neg; apply piece_def)
  change ∀ x, V.mem x O ↔ V.mem x (C V) ∧ ¬ Piece V V.omega (C V) r j x at p
  have o : COpen V O := by
    refine ⟨fun _ h => ((p _).mp h).1,?_⟩
    intro x b
    obtain ⟨_,l,u⟩ := (d.2 _ m).2.1 _ ((p _).mp b).2
    exact ⟨_,l,fun _ a v => (p _).mpr ⟨a,u _ v⟩⟩
  exact (open_event o).neg.agree fun _ b => by rw [p,and_iff_right b,not_not]

theorem hardPair.locus (h : hardPair V π A u v β) (a : closedTests V A)
    (d : ContinuousCover V r g H) (z : ZeroRule V g) (m : V.mem j V.omega) :
    Event V (fun x => (Piece V V.omega (C V) r j (V.app u x) ∧
      V.app (V.app H j) (V.app u x) = V.app v x) ∧ relationWF V V.omega π x) := by
  obtain ⟨B,_,b⟩ := part_cut V A H r j
  have p := a.part d z m b
  have q : Event V (fun y => Piece V V.omega (C V) r j y ∧ V.atPair A y (V.app (V.app H j) y)) :=
    ⟨_,p,fun _ t => (part_iff d m b _).trans (and_iff_right t)⟩
  obtain ⟨w,k,l⟩ := compose h.1 (continuous_borel (d.2 _ m).1)
  apply (((pull_event h.1 (continuous_piece_event d m)).both (equal_event k h.2.1)).both
    (eq_event (pull_event h.1 q) (constant_event V β))).agree
  intro x t
  rw [l _ t,h.2.2 _ t]
  apply and_congr_right
  rintro ⟨y,r⟩
  rw [and_iff_right y,r]

theorem no_hard_pair (d : Grid V π) (t : DyadicAgreement V) (a : closedTests V A)
    (e : vertical V A) (u v : V.obj) (β : Prop) : ¬hardPair V π A u v β := by
  intro h
  obtain ⟨f,p⟩ := ordinalSamples.exists d
  obtain ⟨g,x,y,m,i,c,k,q,z⟩ := h.distinct e p d
  obtain ⟨r,l,H,_,j,b,o,n,w⟩ := t x y c k q
  obtain ⟨α,a₀,r₀⟩ := p.bound_if d (h.locus a b.2.2.1 o n)
  obtain ⟨j₀,m₀,b₀⟩ := high_indices m i a₀
  obtain ⟨u₀,u₁,u₂,v₀,v₁⟩ := w j₀ m₀
  apply r₀ _ (m.2 _ u₁).1 (b₀ _ u₁ u₂)
  obtain ⟨e₁,e₂⟩ := z _ u₁
  rw [e₁,e₂]
  exact ⟨v₀,map_at (b.2.2.1.2 _ n).1.1 v₁⟩

end IU13B2.Dyadic.InternalTree.Loom
