import RelayThrough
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

noncomputable def groundSteps :=
  sheetRequests ++ (asks ciForkSet ++ asks (ciEntry 1 2 0))

noncomputable def localSteps :=
  Classical.choose ciDenseHere :: Classical.choose ciCompatible :: Classical.choose ciLastValid :: jointRequests

structure Reindex (V : ZFCModel.{0}) (P L k χ H A U f D : V.obj) (forms : List Formula) : Prop where
  high : Universe V k χ H
  prod : V.Product U U D
  pick : selectedChecks V P L H A U f forms localSteps
  basic : Rise.Ready V P L A
  height : V.mem V.omegaTwo A
  old : ∀ φ ∈ groundSteps, φ ∈ forms
  top : ∃ B, towerPool V P B 8 ∧ V.mem B H

theorem Reindex.visible_lift [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    (h : LocalFilter V (V.app f Q) (V.app f L) U I) (v : Visible e G₀ I)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (pr : Bank13B2.Prefix V p a x)
    (z : V.app f x ∈ I) (W : Stock E) :
    ∃ t z, liftsAt V A U f Q R L a p (pullLocal V A f I) e G₀ W t z := by
  have i := local_view w.pick w.high s a₀ w.prod h v
  obtain ⟨_,b,c⟩ := w.top
  have j := i.joint_masters w.pick.2.2 (fun _ n => List.mem_append_left _ n)
    (fun _ n => List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ n)))) b c
  have y := w.pick.1.cuts _ _ (w.basic.2.2.2.1 _ s.here a₀) s.right
  have x₀ := w.basic.2.2.2.2.2.1 _ _ _ p₀ a₀ pr
  exact i.successor_lift m (List.mem_append_right _ List.mem_cons_self)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun _ n => w.old _ (List.mem_append_left _ n))
    (fun _ n => w.old _ (List.mem_append_right _ (List.mem_append_left _ n)))
    (fun _ n => w.old _ (List.mem_append_right _ (List.mem_append_right _ n)))
    w.basic.2.1 y.1 p₀ p₁ x₀ pr ⟨x₀,z⟩ j W

theorem Reindex.shorter (w : Reindex V P L k χ H A U f D forms)
    (a₀ : V.mem a A) (i : V.mem a V.omegaTwo) :
    V.mem (V.app f a) (V.app f V.omegaTwo) ∧ V.mem (V.app f a) V.omegaOne ∧
      V.mem (V.app f a) V.omegaTwo ∧ V.app f (V.succ a) = V.succ (V.app f a) := by
  have c := w.pick.1.c
  have x := (c.reflects a₀ w.height).mpr i
  have y := V.laws.omegaOne_spec.1.1.1 _ (own_height c w.height).1 _ x
  have b := w.basic.2.2.2.1 _ i a₀
  refine ⟨x,y,V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ y,V.laws.ext _ _ ?_⟩
  intro t
  rw [c.graph.image b,V.mem_succ]
  constructor
  · rintro ⟨u,m,n,rfl⟩
    exact ((V.mem_succ _ _).mp n).imp (c.reflects m a₀).mpr (congrArg (V.app f))
  rintro (k|rfl)
  · obtain ⟨_,m,n,rfl⟩ := (c.graph.image a₀).mp k
    exact ⟨_,m,(V.mem_succ _ _).mpr (.inl n),rfl⟩
  exact ⟨_,a₀,end_mem V a,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
