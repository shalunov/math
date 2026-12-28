import RelayReachAsks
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

structure risingRows (V : ZFCModel.{0}) (F : V.obj) : Prop where
  graph : V.Map F V.omegaTwo (V.power (C V))
  small : ∀ i, V.mem i V.omegaTwo → V.AtMost (V.app F i) V.omegaOne
  mono : ∀ i j, V.mem j V.omegaTwo → V.mem i j → V.sub (V.app F i) (V.app F j)
  total : ∀ x, V.mem x (C V) → ∃ i, V.mem i V.omegaTwo ∧ V.mem x (V.app F i)

theorem risingRows.row (h : risingRows V F) (m : V.mem a V.omegaTwo) :
    rowOf V F a x ↔ V.mem x (V.app F a) := by
  constructor
  · rintro ⟨b,i,u⟩
    rwa [map_at h.graph i]
  exact fun i => ⟨_,(h.graph.2 _ m).2,i⟩

theorem risingRows.bound {W : (Nat → V.obj) → Prop} (h : risingRows V F)
    (i₀ : V.mem i V.omegaTwo) (r : Recordable V W) (n : Nat) (s : Nat → V.obj) :
    ∃ b, V.mem b V.omegaTwo ∧ reachBound V n W F i b s := by
  induction n generalizing s with
  | zero =>
    by_cases e : ∃ x, V.mem x (C V) ∧ W (push x s)
    · obtain ⟨x,u,v⟩ := e
      obtain ⟨b,j,t⟩ := h.total _ u
      exact ⟨b,j,fun k _ _ => ⟨x,(h.row j).mpr t,by rw [tack_empty]; exact v⟩⟩
    exact ⟨i,i₀,fun k _ u => (e (by rwa [tack_empty] at u)).elim⟩
  | succ n ih =>
    obtain ⟨R,y⟩ := (r.reachesTest n 2 3 1 (push 0 (fun i => i+4))).relate
      (V.app F i) V.omegaTwo (push F (push i s))
    have rel : V.Rel (V.app F i) V.omegaTwo R
        (fun x b => reachBound V n W F i b (push x s)) := by
      refine ⟨y.1,?_⟩
      intro x b m t
      apply (y.2 x b m t).trans
      have e : push x (push b (push F (push i s))) ∘ push 0 (fun j => j+4) = push x s := by
        funext j
        cases j <;> rfl
      exact iff_of_eq (congrArg (reachBound V n W F i b) e)
    obtain ⟨f,f₀,f₁⟩ := select rel (fun x _ => ih (push x s))
    obtain ⟨b,u,v⟩ := bounded_map (h.small _ i₀) f₀
    refine ⟨b,u,?_⟩
    intro k m e
    rw [tack_last] at e ⊢
    have o := (h.row i₀).mp (m (Fin.last n))
    obtain ⟨x,t,p⟩ := f₁ _ o (fun j => k j.castSucc) (fun j => m _) e
    exact ⟨x,(h.row u).mpr (h.mono _ _ u (v _ o) _ ((h.row (f₀.2 _ o).1).mp t)),p⟩

theorem risingRows.reachMap {W : (Nat → V.obj) → Prop} (h : risingRows V F)
    (r : Recordable V W) (n : Nat) (s : Nat → V.obj) :
    ∃ f, V.Map f V.omegaTwo V.omegaTwo ∧
      ∀ i, V.mem i V.omegaTwo → reachBound V n W F i (V.app f i) s := by
  obtain ⟨_,u⟩ := (r.reachesTest n 2 0 1 (fun j => j+3)).relate V.omegaTwo V.omegaTwo (push F s)
  exact select u (fun _ i => h.bound i r n s)

end IU13B2.Dyadic.InternalTree.Loom
