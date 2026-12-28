import RelayLedgerVotes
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

theorem under_bound (d : V.Ordinal i) (m : V.mem x (V.succ i)) :
    V.sub x i ∧ V.Ordinal x := by
  rcases (V.mem_succ _ _).mp m with r|rfl
  · exact ⟨d.1 _ r,ord_mem d r⟩
  exact ⟨fun _ => id,d⟩

theorem first_gap (d : V.Ordinal i) (s : Nat → V.obj) (t₀ : (Nat → V.obj) → Prop)
    (fo : V.D t₀) (step : ∀ a, V.mem a (V.succ i) →
      (∀ x, V.mem x a → t₀ (push x s)) → t₀ (push a s)) :
    ∀ a, V.mem a (V.succ i) → t₀ (push a s) := by
  intro a h
  obtain ⟨C,u⟩ := V.cut (V.succ i) s (fun z => ¬ t₀ z) fo.neg
  by_contra l
  obtain ⟨b,j,k⟩ := V.laws.foundation _ (nonempty_set ((u _).mpr ⟨h,l⟩))
  obtain ⟨z,r⟩ := (u _).mp j
  apply r
  apply step _ z
  intro x t
  by_contra q
  exact k _ t ((u _).mpr ⟨(V.mem_succ _ _).mpr (.inl ((under_bound d z).1 _ t)),q⟩)

theorem followsTo.unique (d : V.Ordinal i) (u : V.sub F X) (v : V.sub H X)
    (m : followsTo V X B f F i) (n : followsTo V X B f H i) : agreesTo V F H i := by
  refine first_gap d (push F (V.env H)) (fun s => agreesTo V (s 1) (s 2) (s 0))
    ⟨_,(agreesTo_fo 1 2 0).choose_spec V⟩ ?_ i ((V.mem_succ _ _).mpr (.inr rfl))
  intro a h r p k
  have hin : early V p i := fun x q => (under_bound d h).1 _ (k x q)
  by_cases b : V.mem p X
  · exact (m p b hin).trans ((tracks_local k r).trans (n p b hin).symm)
  exact ⟨fun l => (b (u _ l)).elim,fun l => (b (v _ l)).elim⟩

theorem followsTo.overlap (d : V.Ordinal i) (s : V.mem a (V.succ i)) (t : V.mem b (V.succ i))
    (u : V.sub F X) (v : V.sub H X)
    (m : followsTo V X B f F a) (n : followsTo V X B f H b)
    (k : early V p a) (l : early V p b) : V.mem p F ↔ V.mem p H := by
  have p₀ := (under_bound d s).2
  have p₁ := (under_bound d t).2
  rcases ord_compare p₀ p₁ with x|x
  · exact (m.before x).unique p₁ u v n p l
  exact m.unique p₀ u v (n.before (p₁.1 _ x)) p k

end IU13B2.Dyadic.InternalTree.Loom
