import RelayLineArc
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m j₀ π τ : V.obj}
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
variable {j₀ : V.obj} {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem gap.constant (h : gap V V.omega (C V) A x k) (w : MatchesWord V x y k) :
    gap V V.omega (C V) A y k := by
  refine ⟨h.1,fun _ p e => h.2.1 _ p (bits_trans w e),?_⟩
  intro j u a
  exact h.2.2 _ u fun _ p e => a _ p (bits_trans
    (bits_symm (InternalTree.shrink w (InternalTree.left h.1 u))) e)

theorem gap.unique (h : gap V V.omega (C V) A x k) (t : gap V V.omega (C V) A x j₀) : k = j₀ := by
  rcases V.omega_ord.2.2 _ _ h.1 t.1 with q|q|q
  · exact q
  · exact (t.2.2 _ q h.2.1).elim
  exact (h.2.2 _ q t.2.1).elim

theorem gap.deep (h : gap V V.omega (C V) A y k) (a : V.mem x (C V)) (b : ¬V.mem x A)
    (m : V.mem j₀ V.omega) (e : MatchesWord V x y j₀) : V.mem j₀ k := by
  rcases V.omega_ord.2.2 _ _ m h.1 with rfl|p|p
  · exact (b (h.2.1 _ a (bits_symm e))).elim
  · exact p
  exact (b (h.2.1 _ a (bits_symm (InternalTree.shrink e (InternalTree.left m p))))).elim

theorem bitNext.fork (h : bitNext V V.omega x y) (m : V.mem k V.omega)
    (w : ¬ MatchesWord V x y k) :
    flatAfter V V.omega x k True ∧ flatAfter V V.omega y k False := by
  obtain ⟨i,n,t,_,_,z⟩ := h
  have u : V.mem i k := by
    rcases V.omega_ord.2.2 _ _ m n with rfl|p|p
    · exact (w t).elim
    · exact (w (InternalTree.shrink t (InternalTree.left n p))).elim
    exact p
  have high (j) (r : V.mem j V.omega) (a : ¬V.mem j k) : V.mem i j := by
    rcases V.omega_ord.2.2 _ _ m r with rfl|p|p
    · exact u
    · exact InternalTree.left r p _ u
    exact (a p).elim
  exact ⟨fun _ p q => iff_true_intro (z _ p (high _ p q)).1,
    fun _ p q => iff_false_intro (z _ p (high _ p q)).2⟩

def borders (V : ZFCModel.{0}) (o x k u v : V.obj) :=
  MatchesWord V x u k ∧ MatchesWord V x v k ∧
  (∀ i, V.mem i o → ¬V.mem i k → ¬V.mem i u) ∧
  (∀ i, V.mem i o → ¬V.mem i k → V.mem i v)

theorem borders.make (V : ZFCModel.{0}) (x : V.obj) {k : V.obj} (m : V.mem k V.omega) :
    ∃ u v, V.mem u (C V) ∧ V.mem v (C V) ∧ borders V V.omega x k u v := by
  obtain ⟨u,h⟩ := V.cut V.omega (push x (V.env k))
    (fun s => V.mem (s 0) (s 1) ∧ V.mem (s 0) (s 2)) (by int16410)
  obtain ⟨v,p⟩ := V.cut V.omega (push x (V.env k))
    (fun s => V.mem (s 0) (s 1) ∨ ¬V.mem (s 0) (s 2)) (by int16410)
  change ∀ j, V.mem j u ↔ V.mem j V.omega ∧ V.mem j x ∧ V.mem j k at h
  change ∀ j, V.mem j v ↔ V.mem j V.omega ∧ (V.mem j x ∨ ¬V.mem j k) at p
  exact ⟨_,_,(V.laws.power_spec _ _).mpr fun _ w => ((h _).mp w).1,
    (V.laws.power_spec _ _).mpr fun _ w => ((p _).mp w).1,
    fun _ w => ⟨fun z => (h _).mpr ⟨V.omega_ord.1 _ m _ w,z,w⟩,fun z => ((h _).mp z).2.1⟩,
    fun _ w => ⟨fun z => (p _).mpr ⟨V.omega_ord.1 _ m _ w,.inl z⟩,
      fun z => ((p _).mp z).2.resolve_right (not_not.mpr w)⟩,
    fun _ _ n t => n ((h _).mp t).2.2,fun _ y n => (p _).mpr ⟨y,.inr n⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
