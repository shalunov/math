import RelayLineUnion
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

theorem last_omission (x : V.obj) :
    ∀ k, V.mem k V.omega → (∀ i, V.mem i k → V.mem i x) ∨
      ∃ i, V.mem i k ∧ ¬ V.mem i x ∧ ∀ j, V.mem j k → V.mem i j → V.mem j x := by
  refine V.induct (V.env x) (fun s => (∀ i, V.mem i (s 0) → V.mem i (s 1)) ∨
      ∃ i, V.mem i (s 0) ∧ ¬ V.mem i (s 1) ∧ ∀ j, V.mem j (s 0) → V.mem i j → V.mem j (s 1))
    (by int16410) (.inl fun _ p => (V.laws.empty_spec _ p).elim) ?_
  intro i m t
  by_cases h : V.mem i x
  · rcases t with e|⟨j,q,r,s⟩
    · left
      intro j p
      rcases (V.mem_succ _ _).mp p with v|rfl
      · exact e _ v
      exact h
    right
    refine ⟨j,(V.mem_succ _ _).mpr (.inl q),r,?_⟩
    intro n p e
    rcases (V.mem_succ _ _).mp p with v|rfl
    · exact s _ v e
    exact h
  right
  refine ⟨i,end_mem _ _,h,?_⟩
  intro j p v
  rcases (V.mem_succ _ _).mp p with e|rfl
  · exact (not_self (InternalTree.left m e _ v)).elim
  exact (not_self v).elim

theorem flatAfter.successor (t : flatAfter V V.omega x k True)
    (a : V.mem x (C V)) (m : V.mem k V.omega) (n : x ≠ V.omega) :
    ∃ y, V.mem y (C V) ∧ bitNext V V.omega x y := by
  apply (highTail.iff V x).mp
  rcases last_omission x _ m with h|⟨i,p,q,r⟩
  · apply (n (same_bits a (lineFull V) ?_)).elim
    intro i e
    by_cases w : V.mem i k
    · exact iff_of_true (h _ w) e
    exact iff_of_true ((t _ e w).mpr trivial) e
  refine ⟨_,V.omega_ord.1 _ m _ p,q,?_⟩
  intro j u v
  by_cases w : V.mem j k
  · exact r _ w v
  exact (t _ u w).mpr trivial

theorem inverts.flip (h : inverts V V.omega x y) (a : V.mem x (C V)) : inverts V V.omega y x := by
  intro i
  rw [h]
  exact ⟨fun e => ⟨(V.laws.power_spec _ _).mp a _ e,fun t => t.2 e⟩,
    fun t => Classical.byContradiction fun r => t.2 ⟨t.1,r⟩⟩

theorem flatAfter.predecessor (t : flatAfter V V.omega x k False)
    (a : V.mem x (C V)) (m : V.mem k V.omega) (n : x ≠ V.empty) :
    ∃ y, V.mem y (C V) ∧ bitNext V V.omega y x := by
  obtain ⟨z,p⟩ := inverts.exists V x
  have r : flatAfter V V.omega z k True :=
    fun _ e b => iff_true_intro ((p _).mpr ⟨e,fun i => (t _ e b).mp i⟩)
  obtain ⟨w,q,s⟩ := r.successor p.real m (by
    intro e
    subst z
    exact n (p.flip a).last)
  obtain ⟨y,g⟩ := inverts.exists V w
  exact ⟨y,g.real,(p.flip a).adjacent g s⟩

end IU13B2.Dyadic.InternalTree.Loom
