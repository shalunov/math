import RelayClimbSigns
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

theorem numericReader.decisions [Countable V.obj] {r : GraphReader V}
    (h : numericReader M r A) (k : readsGraph M r Q₀ R₀ p q τ) :
    simultaneousDecisions M r A := by
  obtain ⟨π,z,a,b,d,m,u,v,t⟩ := h
  refine ⟨π,z,a,b,d,m,u,v,fun _ _ i j β => (t _ _ i j β).1,?_⟩
  intro l w
  have h₀ (x y) (i : V.mem x (C V)) (j : V.mem y (C V)) (β : Prop)
      (f : V.atPair A x y ↔ β) : decidedSign V l π z a b x y β := by
    rcases (t _ _ i j β).1.mp f with c|⟨n,g⟩
    · exact .inl c
    exact .inr ⟨n,uniform_probe M r k d m i j β g (decidingLaws.at_reader w _ _ i j)⟩
  refine ⟨h₀,or_iff_not_imp_right.mpr ?_⟩
  intro n
  refine ⟨π,z,a,b,d,m,u,v,fun x y i j β => ⟨h₀ x y i j β,?_⟩⟩
  rintro (⟨e,y'⟩|⟨e,y'⟩)
  · exact (t _ _ i j β).1.mpr (.inl ⟨e,y'⟩)
  by_contra o
  have s : V.atPair A x y ↔ ¬ β := by
    exact ⟨fun e' b' => o ⟨fun _ => b',fun _ => e'⟩,fun b' => by
      by_contra e'
      exact o ⟨fun n => (e' n).elim,fun n => (b' n).elim⟩⟩
  have z₀ := ((t _ _ i j (¬β)).1.mp s).resolve_left (fun i => e i.1)
  have g := (h₀ _ _ i j (¬β) s).resolve_left (fun i => e i.1)
  apply n
  refine ⟨x,y,i,j,e,β,o,s,fun b => o ((t _ _ i j β).1.mpr (.inr ⟨e,b⟩)),z₀.2,
    y',y'.extract d m i j,g.2,g.2.extract d m i j,?_⟩
  intro l' b
  have ax : readSide M (probes V r π z x y) (decidingLaws l') := by
    intro θ a
    rcases List.mem_append.mp a with a|a
    · exact labelLaws.true_in _ _ _ a
    rcases List.mem_append.mp a with a|a
    · exact belowLaws.true_in _ _ _ _ a
    exact b _ a
  exact (uniform_probe M r k d m i j _ z₀.2 ax).extract d m i j

end IU13B2.Dyadic.InternalTree.Loom
