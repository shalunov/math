import ClassOperations16410
/-! The actual membership structure on the constructible subtype satisfies
the ZF axioms. No choice, GCH, or interpretations of the named alephs
of a new ZFCModel are inferred from this result. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}}

theorem obj_ext (a b : Obj M) (e : ∀ x, mem M x a ↔ mem M x b) : a=b := by
  apply Subtype.ext
  exact M.laws.ext _ _ fun x => ⟨fun h => (e ⟨x,inL_down a.2 h⟩).mp h,
    fun h => (e ⟨x,inL_down b.2 h⟩).mpr h⟩

theorem obj_pair (a b x : Obj M) : mem M x (pairL M a b) ↔ x=a ∨ x=b :=
  (M.laws.pair_spec _ _ _).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

theorem obj_union (a x : Obj M) : mem M x (unionL M a) ↔ ∃ b, mem M b a ∧ mem M x b := by
  apply (M.laws.union_spec _ _).trans
  constructor
  · rintro ⟨b,m,w⟩;exact ⟨⟨b,inL_down a.2 m⟩,m,w⟩
  rintro ⟨b,m,w⟩;exact ⟨b.val,m,w⟩

theorem obj_power (a x : Obj M) : mem M x (powerL M a) ↔ ∀ y, mem M y x → mem M y a := by
  apply (powL_iff _ _ _).trans
  exact ⟨fun h y m => h.1 _ m,fun t => ⟨fun y m => t ⟨y,inL_down x.2 m⟩ m,x.2⟩⟩

theorem obj_infinity (M : ZFCModel.{0}) :
    (mem M (emptyL M) (omegaL M) ∧ ∀ x, mem M x (omegaL M) → mem M (sucL M x) (omegaL M)) ∧
    ∀ a, (mem M (emptyL M) a ∧ ∀ x, mem M x a → mem M (sucL M x) a) →
      ∀ y, mem M y (omegaL M) → mem M y a := by
  refine ⟨⟨M.laws.infinity.1.1,fun _ h => M.laws.infinity.1.2 _ h⟩,fun a h y m => ?_⟩
  exact M.laws.infinity.2 a.val ⟨h.1,fun x w => h.2 ⟨x,inL_down a.2 w⟩ w⟩ _ m

theorem obj_foundation (a : Obj M) (h : a≠emptyL M) :
    ∃ b, mem M b a ∧ ∀ x, mem M x b → ¬mem M x a := by
  obtain ⟨b,m,p⟩ := M.laws.foundation a.val (fun e => h (Subtype.ext e))
  exact ⟨⟨b,inL_down a.2 m⟩,m,fun x => p x.val⟩

theorem obj_separation (p : Formula) (s : Nat → Obj M) (a : Obj M) :
    ∃ b, ∀ x, mem M x b ↔ mem M x a ∧ p.holds (mem M) (push x s) := by
  obtain ⟨b,m,w⟩ := class_separation a.2 p (fun i => (s i).val) (fun i => (s i).2)
  refine ⟨⟨b,m⟩,fun x => ?_⟩
  have e : (fun i => (push x s i).val)=push x.val (fun i => (s i).val) := by
    funext i;cases i <;> rfl
  rw [obj_truth,e];exact w _

theorem obj_replacement (p : Formula) (s : Nat → Obj M) (a : Obj M)
    (h : ∀ x, mem M x a → ∃ y, p.holds (mem M) (push y (push x s)) ∧
      ∀ z, p.holds (mem M) (push z (push x s)) → z=y) :
    ∃ b, ∀ y, mem M y b ↔ ∃ x, mem M x a ∧ p.holds (mem M) (push y (push x s)) := by
  obtain ⟨b,m,w⟩ := class_replacement a.2 p (fun i => (s i).val) (fun i => (s i).2) (by
    intro x hx
    let c : Obj M := ⟨x,inL_down a.2 hx⟩
    obtain ⟨y,q,u⟩ := h c hx
    refine ⟨y.val,⟨y.2,(obj_truth₂ p s c y).mp q⟩,?_⟩
    rintro z ⟨hz,t⟩
    exact congrArg Subtype.val (u ⟨z,hz⟩ ((obj_truth₂ p s c _).mpr t)))
  refine ⟨⟨b,m⟩,fun y => (w y.val).trans ?_⟩
  rw [and_iff_right y.2]
  constructor
  · rintro ⟨x,hx,r⟩; exact ⟨⟨x,inL_down a.2 hx⟩,hx,(obj_truth₂ p s _ y).mpr r⟩
  rintro ⟨x,hx,r⟩; exact ⟨x.val,hx,(obj_truth₂ p s x y).mp r⟩

/-- Relative ZF on the literal constructible subtype, with both full
schemes expressed via the original Formula.holds. -/
theorem constructible_zf (M : ZFCModel.{0}) :
    (∀ a b, (∀ x, mem M x a ↔ mem M x b) → a=b) ∧
    (∀ x, ¬mem M x (emptyL M)) ∧
    (∀ a b x, mem M x (pairL M a b) ↔ x=a ∨ x=b) ∧
    (∀ a x, mem M x (unionL M a) ↔ ∃ b, mem M b a ∧ mem M x b) ∧
    (∀ a x, mem M x (powerL M a) ↔ ∀ y, mem M y x → mem M y a) ∧
    ((mem M (emptyL M) (omegaL M) ∧ ∀ x, mem M x (omegaL M) → mem M (sucL M x) (omegaL M)) ∧
      ∀ a, (mem M (emptyL M) a ∧ ∀ x, mem M x a → mem M (sucL M x) a) →
        ∀ y, mem M y (omegaL M) → mem M y a) ∧
    (∀ a, a≠emptyL M → ∃ b, mem M b a ∧ ∀ x, mem M x b → ¬mem M x a) ∧
    (∀ (p : Formula) s a, ∃ b, ∀ x, mem M x b ↔ mem M x a ∧ p.holds (mem M) (push x s)) ∧
    (∀ (p : Formula) s a, (∀ x, mem M x a → ∃ y, p.holds (mem M) (push y (push x s)) ∧
        ∀ z, p.holds (mem M) (push z (push x s)) → z=y) →
      ∃ b, ∀ y, mem M y b ↔ ∃ x, mem M x a ∧ p.holds (mem M) (push y (push x s))) :=
  ⟨obj_ext,fun _ => M.laws.empty_spec _,obj_pair,obj_union,obj_power,obj_infinity M,
    obj_foundation,obj_separation,obj_replacement⟩

theorem constructible_zf_of_con (h : ConZFC) :
    ∃ M : ZFCModel.{0}, (∀ a, M.Ordinal a → InL M a) ∧
      (∀ a, M.Ordinal a → Exact M a) ∧
      (∀ a k, M.Ordinal a → M.InfiniteCard k → M.AtMost a k → M.AtMost (L M a) k) ∧
      (∀ (p : Formula) s a, ∃ b, ∀ x, mem M x b ↔ mem M x a ∧ p.holds (mem M) (push x s)) ∧
      (∀ (p : Formula) s a, (∀ x, mem M x a → ∃ y, p.holds (mem M) (push y (push x s)) ∧
          ∀ z, p.holds (mem M) (push z (push x s)) → z=y) →
        ∃ b, ∀ y, mem M y b ↔ ∃ x, mem M x a ∧ p.holds (mem M) (push y (push x s))) := by
  obtain ⟨M⟩ := h
  exact ⟨M,fun _ => inL_ordinal,fun _ => ordinals_at,fun _ _ => L_bound,
    obj_separation,obj_replacement⟩
end IU16410.Construct
