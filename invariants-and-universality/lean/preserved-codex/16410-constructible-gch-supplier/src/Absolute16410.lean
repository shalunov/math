import ThinSeq16410

/-! Uniform membership formulas on transitive domains containing ω. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f : M.obj}

structure World (M : ZFCModel.{0}) (D : M.obj → Prop) : Prop where
  down : ∀ {x y}, D x → M.mem y x → D y
  nat : D M.omega

theorem World.zero (h : World M D) : D M.empty := h.down h.nat M.laws.infinity.1.1
theorem World.right (h : World M D) (a : D f) (b : M.atPair f x y) : D y :=
  h.down (h.down (h.down a b) ((M.laws.pair_spec _ _ _).mpr (.inr rfl)))
    ((M.laws.pair_spec _ _ _).mpr (.inr rfl))

theorem universeL (M : ZFCModel.{0}) : World M (InL M) :=
  ⟨fun a b => inL_down a b, inL_ordinal M.omega_ord⟩

def truth (M : ZFCModel.{0}) (D : M.obj → Prop) (e : Nat → M.obj) : Formula → Prop
  | .eq i j => e i = e j
  | .mem i j => M.mem (e i) (e j)
  | .bot => False
  | .imp p q => truth M D e p → truth M D e q
  | .all p => ∀ x, D x → truth M D (push x e) p

theorem truthL (M : ZFCModel.{0}) (e p) :
    truth M (InL M) e p ↔ sat M e p := by
  induction p generalizing e with
  | imp _ _ u v => exact imp_congr (u _) (v _)
  | all _ u => exact forall_congr' fun _ => imp_congr Iff.rfl (u _)
  | _ => exact Iff.rfl

theorem truthSet (M : ZFCModel.{0}) (A e p) :
    truth M (fun x => M.mem x A) e p ↔ relHolds M A e p := by
  induction p generalizing e with
  | imp _ _ u v => exact imp_congr (u _) (v _)
  | all _ u => exact forall_congr' fun _ => imp_congr Iff.rfl (u _)
  | _ => exact Iff.rfl

theorem truthFull (M : ZFCModel.{0}) (e p) :
    truth M (fun _ => True) e p ↔ p.holds M.mem e := by
  induction p generalizing e with
  | imp _ _ u v => exact imp_congr (u _) (v _)
  | all _ u => exact forall_congr' fun _ => (imp_congr Iff.rfl (u _)).trans true_imp_iff
  | _ => exact Iff.rfl

abbrev Pred := ∀ M : ZFCModel.{0}, (M.obj → Prop) → (Nat → M.obj) → Prop
def U (P : Pred) : Prop :=
  ∃ p : Formula, ∀ (M : ZFCModel.{0}) D, World M D → ∀ s : Nat → M.obj, (∀ i, D (s i)) →
    (truth M D s p ↔ P M D s)

namespace U
variable {P Q : Pred}
theorem test (h : U P) (M : ZFCModel.{0}) :
    Test M (fun s => P M (InL M) (fun i => (s i).val)) := by
  obtain ⟨p,e⟩ := h
  exact ⟨p,fun s => (obj_truth p s).trans ((truthL _ _ _).symm.trans
    (e M _ (universeL _) _ (fun i => (s i).property)))⟩

theorem congr (h : U P) (e : ∀ (M : ZFCModel.{0}) D, World M D → ∀ s : Nat → M.obj,
    (∀ i, D (s i)) → (P M D s ↔ Q M D s)) : U Q := by
  obtain ⟨p,f⟩ := h
  exact ⟨p,fun M D a s b => (f M D a s b).trans (e M D a s b)⟩

theorem mem (i j : Nat) : U (fun M _ s => M.mem (s i) (s j)) :=
  ⟨.mem i j,fun _ _ _ _ _ => Iff.rfl⟩
theorem eq (i j : Nat) : U (fun _ _ s => s i=s j) :=
  ⟨.eq i j,fun _ _ _ _ _ => Iff.rfl⟩
theorem imp (h : U P) (g : U Q) : U (fun M D s => P M D s → Q M D s) := by
  obtain ⟨p,u⟩ := h; obtain ⟨q,v⟩ := g
  exact ⟨.imp p q,fun M D a s b => imp_congr (u M D a s b) (v M D a s b)⟩
theorem neg (h : U P) : U (fun M D s => ¬ P M D s) :=
  h.imp (Q := fun _ _ _ => False) ⟨.bot,fun _ _ _ _ _ => Iff.rfl⟩
theorem both (h : U P) (g : U Q) : U (fun M D s => P M D s ∧ Q M D s) :=
  (h.imp g.neg).neg.congr fun _ _ _ _ _ => by tauto
theorem either (h : U P) (g : U Q) : U (fun M D s => P M D s ∨ Q M D s) :=
  (h.neg.imp g).congr fun _ _ _ _ _ => by tauto
theorem iff (h : U P) (g : U Q) : U (fun M D s => P M D s ↔ Q M D s) :=
  ((h.imp g).both (g.imp h)).congr fun _ _ _ _ _ => iff_iff_implies_and_implies.symm

abbrev Family := ∀ M : ZFCModel.{0}, (M.obj → Prop) → (Nat → M.obj) → M.obj → Prop
variable {R : Family}
theorem every (h : U (fun M D s => R M D (fun i => s (i+1)) (s 0))) :
    U (fun M D s => ∀ x, D x → R M D s x) := by
  obtain ⟨p,e⟩ := h
  refine ⟨.all p,fun M D a s b => forall_congr' fun x => imp_congr_right fun hx => ?_⟩
  exact e M D a (push x s) (by rintro (_|i); exact hx; exact b _)
theorem some (h : U (fun M D s => R M D (fun i => s (i+1)) (s 0))) :
    U (fun M D s => ∃ x, D x ∧ R M D s x) :=
  (every (R := fun M D s x => ¬ R M D s x) h.neg).neg.congr fun _ _ _ _ _ => by simp
theorem allIn (i : Nat) (h : U (fun M D s => R M D (fun k => s (k+1)) (s 0))) :
    U (fun M D s => ∀ x, M.mem x (s i) → R M D s x) :=
  (every (R := fun M D s x => M.mem x (s i) → R M D s x) ((mem 0 (i+1)).imp h)).congr
    fun _ _ a _ b => ⟨fun g x u => g x (a.down (b _) u) u,fun g x _ => g x⟩
theorem exIn (i : Nat) (h : U (fun M D s => R M D (fun k => s (k+1)) (s 0))) :
    U (fun M D s => ∃ x, M.mem x (s i) ∧ R M D s x) :=
  (some (R := fun M D s x => M.mem x (s i) ∧ R M D s x) ((mem 0 (i+1)).both h)).congr
    fun _ _ a _ b => ⟨fun ⟨x,_,m,v⟩ => ⟨x,m,v⟩,fun ⟨x,m,v⟩ => ⟨x,a.down (b _) m,m,v⟩⟩
theorem sub (i j : Nat) : U (fun M _ s => M.sub (s i) (s j)) :=
  allIn i (R := fun M _ s x => M.mem x (s j)) (mem 0 (j+1))

theorem ord (i : Nat) : U (fun M _ s => M.Ordinal (s i)) := by
  have h : U (fun M _ s => (∀ x, M.mem x (s i) → M.sub x (s i)) ∧
      (∀ x, M.mem x (s i) → ∀ y, M.mem y x → M.sub y x) ∧
      ∀ x, M.mem x (s i) → ∀ y, M.mem y (s i) → x=y ∨ M.mem x y ∨ M.mem y x) := by
    repeat first | apply U.allIn | apply U.either | apply U.eq
                 | apply U.both | apply U.mem
  exact h.congr fun _ _ _ _ _ => and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun f x y a b => f x a y b,fun f x a y b => f x y a b⟩)

end U
end Readback
end IU16410.Construct
