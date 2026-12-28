import RelayClock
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

theorem Reindex.inverse_clock (w : Reindex V P L k χ H A U f D forms)
    (small : V.sub (V.app f V.omegaTwo) X) (top : V.mem (V.app f V.omegaTwo) X) :
    ∃ ρ, Clock V X A ρ (V.app f V.omegaTwo) ∧ V.app ρ (V.app f V.omegaTwo) = V.omegaTwo ∧
      ∀ a, V.mem a A → V.mem a V.omegaTwo → V.app ρ (V.app f a) = a := by
  have c := w.pick.1.c
  obtain ⟨ρ,m,t⟩ := reverse_times c w.basic.1 X
  have s := t _ w.height top
  have a : ∀ i, V.mem i A → V.mem i V.omegaTwo → V.app ρ (V.app f i) = i :=
    fun _ u v => t _ u (small _ (w.shorter u v).1)
  have e := t _ w.basic.1 (by rw [w.clock.starts]; exact small _ (own_height c w.height).2.1)
  rw [w.clock.starts] at e
  refine ⟨ρ,⟨m,e,?_,?_,?_⟩,s,a⟩
  · intro i _ h
    obtain ⟨_,y,l,rfl⟩ := (c.graph.image w.height).mp h
    rwa [a _ y l]
  · intro i _ h
    obtain ⟨_,y,l,rfl⟩ := (c.graph.image w.height).mp h
    rw [a _ y l,←(w.shorter y l).2.2.2,a _ (w.basic.2.2.2.1 _ l y) (next_coord l)]
  intro i k _ _ g n y
  obtain ⟨_,x,l,rfl⟩ := (c.graph.image w.height).mp n
  rw [a _ x l]
  have o := V.laws.omegaTwo_spec.1.1
  rcases y with y|rfl
  · obtain ⟨_,b,j',rfl⟩ := (c.graph.image w.height).mp y
    rw [a _ b j']
    rcases ord_compare (ord_mem o j') (ord_mem o l) with u|u
    · exact u
    exact (not_self (g _ ((c.reflects b x).mpr u))).elim
  rw [s]
  exact o.1 _ l

theorem Reindex.cut_limit (w : Reindex V P L k χ H A U f D forms) :
    NoLast V (V.app f V.omegaTwo) := by
  intro i u
  obtain ⟨_,x,y,rfl⟩ := (w.pick.1.c.graph.image w.height).mp u
  rw [←(w.shorter x y).2.2.2]
  exact (w.shorter (w.basic.2.2.2.1 _ y x) (next_coord y)).1

end IU13B2.Dyadic.InternalTree.Loom
