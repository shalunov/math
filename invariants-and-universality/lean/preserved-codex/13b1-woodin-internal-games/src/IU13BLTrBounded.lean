import IU13BLTrAssignments

/-! Bounded tests on transitive sets. A renaming reserves coordinates
below k. Each quantifier takes one fresh coordinate. The resulting
predicate is represented by the actual paired formula algebra. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel Emb

def Bounded (M : ZFCModel.{0}) (P : (Nat → M.obj) → Prop) :=
  ∀ (ρ : Nat → Nat) (k : Nat), (∀ i, ρ i < k) →
    ∃ Q : Pred M, Adm M Q ∧ ∀ X, M.isTrans X → ∀ v : Nat → M.obj,
      (∀ i, M.mem (v (ρ i)) X) → (Q X v ↔ P (fun i => v (ρ i)))

namespace Bounded
variable {M : ZFCModel.{0}} {P Q : (Nat → M.obj) → Prop}
  {F : (Nat → M.obj) → M.obj → Prop} {X N j : M.obj}

theorem atom (M : ZFCModel.{0}) (i j : Nat) :
    Bounded M (fun s => M.mem (s i) (s j)) :=
  fun ρ _ _ => ⟨_,member M (ρ i) (ρ j),fun _ _ _ _ => Iff.rfl⟩

theorem eq (M : ZFCModel.{0}) (i j : Nat) :
    Bounded M (fun s => s i = s j) :=
  fun ρ _ _ => ⟨_,equal M (ρ i) (ρ j),fun _ _ _ _ => Iff.rfl⟩

theorem congr (h : Bounded M P) (e : ∀ s, P s ↔ Q s) : Bounded M Q := by
  have k : P = Q := funext fun s => propext (e s)
  rwa [← k]

theorem neg (h : Bounded M P) : Bounded M (fun s => ¬P s) := by
  intro ρ k l
  obtain ⟨_,p,e⟩ := h ρ k l
  exact ⟨_,p.neg,fun X t v m => not_congr (e X t v m)⟩

theorem both (h : Bounded M P) (g : Bounded M Q) : Bounded M (fun s => P s ∧ Q s) := by
  intro ρ k l
  obtain ⟨_,p,e⟩ := h ρ k l
  obtain ⟨_,q,f⟩ := g ρ k l
  exact ⟨_,p.and q,fun X t v m => and_congr (e X t v m) (f X t v m)⟩

theorem either (h : Bounded M P) (g : Bounded M Q) : Bounded M (fun s => P s ∨ Q s) := by
  intro ρ k l
  obtain ⟨_,p,e⟩ := h ρ k l
  obtain ⟨_,q,f⟩ := g ρ k l
  exact ⟨_,p.or q,fun X t v m => or_congr (e X t v m) (f X t v m)⟩

theorem imp (h : Bounded M P) (g : Bounded M Q) : Bounded M (fun s => P s → Q s) := by
  intro ρ k l
  obtain ⟨_,p,e⟩ := h ρ k l
  obtain ⟨_,q,f⟩ := g ρ k l
  exact ⟨_,p.imp q,fun X t v m => imp_congr (e X t v m) (f X t v m)⟩

theorem iff (h : Bounded M P) (g : Bounded M Q) : Bounded M (fun s => P s ↔ Q s) :=
  ((h.imp g).both (g.imp h)).congr fun _ => ⟨fun t => ⟨t.1,t.2⟩,fun t => ⟨t.mp,t.mpr⟩⟩

theorem guarded (h : Bounded M (fun s => F (fun i => s (i+1)) (s 0)))
    (guard : ∀ X, M.isTrans X → ∀ s, (∀ i, M.mem (s i) X) → ∀ x, F s x → M.mem x X) :
    Bounded M (fun s => ∃ x, F s x) := by
  intro ρ k l
  have lt (i) : push k ρ i < k+1 := by
    cases i with
    | zero => exact Nat.lt_succ_self _
    | succ a => exact Nat.lt_succ_of_lt (l a)
  obtain ⟨Q,p,e⟩ := h (push k ρ) (k+1) lt
  refine ⟨_,p.some k,fun X t v m => ?_⟩
  have test (a) (ma : M.mem a X) :
      Q X (Function.update v k a) ↔ F (fun i => v (ρ i)) a := by
    have shift (i) : Function.update v k a (ρ i) = v (ρ i) :=
      Function.update_of_ne (Nat.ne_of_lt (l i)) _ _
    have ok (i) : M.mem (Function.update v k a (push k ρ i)) X := by
      cases i with
      | zero => simpa only [push,Function.update_self]
      | succ i => simpa only [push,shift] using m i
    exact (e X t _ ok).trans (by simp only [push,shift,Function.update_self])
  exact ⟨fun ⟨a,u,w⟩ => ⟨a,(test a u).mp w⟩,
    fun ⟨a,w⟩ => ⟨a,guard X t _ m a w,(test a (guard X t _ m a w)).mpr w⟩⟩

theorem guardedAll (h : Bounded M (fun s => F (fun i => s (i+1)) (s 0)))
    (guard : ∀ X, M.isTrans X → ∀ s, (∀ i, M.mem (s i) X) → ∀ x, ¬F s x → M.mem x X) :
    Bounded M (fun s => ∀ x, F s x) :=
  (guarded (F := fun s x => ¬F s x) h.neg guard).neg.congr fun _ => by simp

theorem some (i : Nat) (h : Bounded M (fun s => F (fun a => s (a+1)) (s 0))) :
    Bounded M (fun s => ∃ x, M.mem x (s i) ∧ F s x) :=
  guarded (F := fun s x => M.mem x (s i) ∧ F s x)
    ((atom M 0 (i+1)).both h) (fun _ tx _ m _ p => tx _ (m _) _ p.1)

theorem every (i : Nat) (h : Bounded M (fun s => F (fun a => s (a+1)) (s 0))) :
    Bounded M (fun s => ∀ x, M.mem x (s i) → F s x) :=
  guardedAll (F := fun s x => M.mem x (s i) → F s x)
    ((atom M 0 (i+1)).imp h) (fun _ tx _ m _ p => tx _ (m i) _
      (Classical.byContradiction fun n => p fun h => (n h).elim))

def pack (a b c d e f : M.obj) := push a (push b (push c (push d (push e (M.env f)))))

theorem transfer6 (h : Bounded M P) (e : Elementary M X N j)
    (tx : M.isTrans X) (tn : M.isTrans N) {a b c d f g : M.obj}
    (ma : M.mem a X) (mb : M.mem b X) (mc : M.mem c X)
    (md : M.mem d X) (mf : M.mem f X) (mg : M.mem g X) :
    P (pack (M := M) a b c d f g) ↔
      P (pack (M := M) (M.app j a) (M.app j b) (M.app j c)
        (M.app j d) (M.app j f) (M.app j g)) := by
  let v := pack (M := M) a b c d f g
  let ρ (i : Nat) := min i 5
  obtain ⟨Q,k,r⟩ := h ρ 6 (fun i => by unfold ρ; omega)
  have l : ∀ i, M.mem (v i) X := by
    rintro (_|_|_|_|_|i)
    · exact ma
    · exact mb
    · exact mc
    · exact md
    · exact mf
    · exact mg
  have same : (fun i => v (ρ i)) = v := by
    funext i
    by_cases low : i < 5
    · exact congrArg v (min_eq_left (Nat.le_of_lt low))
    have eq : ρ i = 5 := min_eq_right (by omega)
    rw [eq]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    rw [Nat.add_comm]
    rfl
  have img : (fun i => M.app j (v (ρ i))) =
      pack (M := M) (M.app j a) (M.app j b) (M.app j c)
        (M.app j d) (M.app j f) (M.app j g) := by
    funext i
    rw [show v (ρ i) = v i from congrFun same i]
    rcases i with _|_|_|_|_|i <;> rfl
  have a₀ := r X tx v (fun i => l (ρ i))
  have a₁ := r N tn (fun i => M.app j (v i)) (fun i => (e.1.2 _ (l (ρ i))).1)
  rw [same] at a₀
  rw [img] at a₁
  exact a₀.symm.trans ((transfer e k l).trans a₁)

end Bounded
end IU13B1.Large.Lift
