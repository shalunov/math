import ShuttleMarked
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem Marked.diagonal (q : Marked V α X R β₀ f B T g x) (h : V.mem i α) :
    V.mem (V.app f (V.ordered i i)) B ↔ V.app g i = x := by
  rw [q.bit _ _ h h]
  exact ⟨fun v => (v.resolve_left not_self).2,fun e => .inr ⟨rfl,e⟩⟩

theorem Marked.relation (q : Marked V α X R β₀ f B T g x)
    (h : V.mem i α) (w : V.mem j α) :
    V.mem (V.app g i) (V.app g j) ↔ i ≠ j ∧ V.mem (V.app f (V.ordered i j)) B := by
  rw [q.bit _ _ h w]
  exact ⟨fun m => ⟨fun e => not_self (show V.mem (V.app g j) (V.app g j) by rwa [e] at m),.inl m⟩,
    fun v => v.2.resolve_right (fun z => v.1 z.1)⟩

theorem marked_equal {R' β' : V.obj}
    (u : Marked V α X R β₀ f B T g x) (v : Marked V α Y R' β' k B S l y) :
    (∀ i, V.mem i α → V.app g i = V.app l i) ∧ x = y := by
  obtain ⟨rfl,rfl,rfl⟩ := ordinal_tape_unique u.addresses v.addresses
  have step (i) (m : V.mem i α) : V.app g i = V.app l i := by
    obtain ⟨D,w⟩ := V.cut T (push g (V.env l))
      (fun s => ∃ i z, V.atPair (s 1) i (s 0) ∧ V.atPair (s 2) i z ∧ s 0 ≠ z) (by int16410)
    change ∀ a, V.mem a D ↔ V.mem a T ∧ ∃ j z, V.atPair g j a ∧ V.atPair l j z ∧ a ≠ z at w
    have bad (j) (h : V.mem j α) (n : V.app g j ≠ V.app l j) : V.mem (V.app g j) D :=
      (w _).mpr ⟨(u.map.2 _ h).1,j,_,(u.map.2 _ h).2,(v.map.2 _ h).2,n⟩
    by_contra e
    obtain ⟨a,b,d⟩ := V.laws.foundation D (fun z => V.laws.empty_spec _ (z ▸ bad _ m e))
    obtain ⟨a₀,j,z,q,r,n⟩ := (w _).mp b
    have h := (pair_domain u.map q).1
    have p (t) (t₀ : V.mem t α) : V.mem (V.app g t) a ↔ V.mem (V.app l t) z := by
      rw [←map_at u.map q,←map_at v.map r,u.relation t₀ h,v.relation t₀ h]
    have same (t) (t₀ : V.mem t α) (t₁ : V.mem (V.app g t) a) : V.app g t = V.app l t :=
      Classical.byContradiction fun l₀ => d _ t₁ (bad _ t₀ l₀)
    apply n
    apply V.laws.ext
    intro w₀
    constructor
    · intro b₀
      obtain ⟨i₀,s,rfl⟩ := u.total _ (u.trans _ a₀ _ b₀)
      rw [same _ s b₀]
      exact (p _ s).mp b₀
    intro b₀
    obtain ⟨i₀,s,rfl⟩ := v.total _ (v.trans _ (pair_domain v.map r).2 _ b₀)
    have eq := (p _ s).mpr b₀
    rwa [←same _ s eq]
  obtain ⟨i,h,p⟩ := u.total _ u.root
  exact ⟨step,p.symm.trans ((step _ h).trans ((v.diagonal h).mp ((u.diagonal h).mpr p)))⟩

end IU13B2.Dyadic.InternalTree.Loom
