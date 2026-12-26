import J821Final
open IU16410 IU823FO
noncomputable section
namespace IU821FO.Uniform
universe u
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/- Uniformity audit. Use only IU16410.Formula and its actual holds.
Each existential formula precedes the quantifier over structures.
Renaming allows all unused external slots to be syntactically closed. -/
abbrev E (M : Model.{u}) := Nat → M.obj
def tail {X : Type u} (s : Nat → X) : Nat → X := fun n => s (n+1)
def top (r : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => (r n)+1
def ren (r : Nat → Nat) : Formula → Formula
 | .eq i j => .eq (r i) (r j)
 | .mem i j => .mem (r i) (r j)
 | .bot => .bot
 | .imp a b => .imp (ren r a) (ren r b)
 | .all a => .all (ren (top r) a)
def Scoped (n : Nat) : Formula → Prop
 | .eq i j | .mem i j => i < n ∧ j < n
 | .bot => True
 | .imp a b => Scoped n a ∧ Scoped n b
 | .all a => Scoped (n+1) a

theorem ren_scoped (r : Nat → Nat) (n : Nat) (e : ∀ i, r i < n) (a : Formula) :
    Scoped n (ren r a) := by
  induction a generalizing r n with
  | eq i j | mem i j => exact ⟨e i,e j⟩
  | bot => exact trivial
  | imp _ _ i j => exact ⟨i _ _ e,j _ _ e⟩
  | all _ i =>
    exact i (top r) (n+1) (fun k => by
      cases k with
      | zero => exact Nat.zero_lt_succ _
      | succ l => exact Nat.succ_lt_succ (e l))
theorem ren_holds (M : Model.{u}) (s : E M) (r : Nat → Nat) (a : Formula) :
    (ren r a).holds M.mem s ↔ a.holds M.mem (fun i => s (r i)) := by
  induction a generalizing r s with
  | eq | mem | bot => exact Iff.rfl
  | imp _ _ i j => exact imp_congr (i _ _) (j _ _)
  | all _ i =>
    rw [ren,Formula.holds,Formula.holds]
    apply forall_congr'
    intro x
    rw [i]
    rw [show (fun j => push x s (top r j)) = push x (fun j => s (r j)) from by
      funext j; cases j <;> rfl]

def U (p : ∀ M : Model.{u}, E M → Prop) :=
  ∃ φ : Formula, ∀ (M : Model.{u}) (s : E M), φ.holds M.mem s ↔ p M s
def T (f : ∀ M : Model.{u}, E M → M.obj) :=
  U fun M s => s 0 = f M (tail s)

variable {p q : ∀ M : Model.{u}, E M → Prop}
variable {f g : ∀ M : Model.{u}, E M → M.obj}
variable {i j : ∀ M : Model.{u}, E M → N M}
variable {x y : ∀ M : Model.{u}, E M → Real M}

theorem U.imp (d : U p) (e : U q) : U fun M s => p M s → q M s := by
  obtain ⟨a,h⟩ := d; obtain ⟨b,k⟩ := e
  exact ⟨.imp a b,fun M s => imp_congr (h M s) (k M s)⟩
theorem U.neg (d : U p) : U fun M s => ¬p M s :=
  d.imp (q:=fun _ _ => False) ⟨.bot,fun _ _ => Iff.rfl⟩
theorem U.change (d : U p) (e : ∀ M s, p M s ↔ q M s) : U q := by
  obtain ⟨a,h⟩ := d; exact ⟨a,fun M s => (h _ _).trans (e M s)⟩
theorem U.and (d : U p) (e : U q) : U fun M s => p M s ∧ q M s :=
  (d.imp e.neg).neg.change fun _ _ => by simp
theorem U.or (d : U p) (e : U q) : U fun M s => p M s ∨ q M s :=
  (d.neg.imp e).change fun M s => by by_cases h : p M s <;> simp [h]
theorem U.iff (d : U p) (e : U q) : U fun M s => p M s ↔ q M s :=
  ((d.imp e).and (e.imp d)).change fun _ _ => iff_iff_implies_and_implies.symm
theorem U.rename (d : U p) (r : Nat → Nat) : U fun M s => p M (fun i => s (r i)) := by
  obtain ⟨a,h⟩ := d; exact ⟨ren r a,fun M s => (ren_holds M s r a).trans (h _ _)⟩
theorem U.up (d : U p) : U fun M s => p M (tail s) := d.rename Nat.succ
theorem U.all {r : ∀ M : Model.{u}, E M → M.obj → Prop}
    (u : U fun M s => r M (tail s) (s 0)) : U fun M s => ∀ a, r M s a := by
  obtain ⟨φ,h⟩ := u
  exact ⟨.all φ,fun M s => forall_congr' fun x => h M (push x s)⟩
theorem U.ex {r : ∀ M : Model.{u}, E M → M.obj → Prop}
    (u : U fun M s => r M (tail s) (s 0)) : U fun M s => ∃ a, r M s a :=
  (U.all (r:=fun M s a => ¬r M s a) u.neg).neg.change fun _ _ => by simp

theorem T.at (n : Nat) : T.{u} fun _ s => s n := ⟨.eq 0 (n+1),fun _ _ => Iff.rfl⟩
theorem T.up (h : T f) : T fun M s => f M (tail s) :=
  U.rename h (top Nat.succ)
theorem T.eq (h : T f) (k : T g) : U fun M s => f M s = g M s :=
  (U.ex (r:=fun M s x => x = f M s ∧ x = g M s) (U.and h k)).change fun _ _ => by simp
theorem T.mem (h : T f) (k : T g) : U fun M s => M.mem (f M s) (g M s) := by
  have t : U fun (M : Model.{u}) s => M.mem (s 1) (s 0) := ⟨.mem 1 0,fun _ _ => Iff.rfl⟩
  have v := U.ex (r:=fun M s y => y = g M (tail s) ∧ M.mem (s 0) y) (U.and k.up t)
  exact (U.ex (r:=fun M s x => x = f M s ∧ ∃ y, y = g M s ∧ M.mem x y)
    (U.and h v)).change fun _ _ => by simp
theorem T.pick {r : ∀ M : Model.{u}, E M → M.obj → Prop}
    (hb : T f) (d : U fun M s => r M (tail s) (s 0)) :
    T fun M s => IU823FO.pick (f M s) (r M s) := by
  have k := d.rename (top Nat.succ)
  have v := d.and (U.all (r:=fun M s z => r M (tail s) z → z = s 0)
    (k.imp ((T.at 0).eq (T.at 1))))
  exact (v.or (U.and hb (U.ex (r:=fun M s y => r M s y ∧ ∀ z, r M s z → z = y)
    v).neg.up)).change (fun _ _ => (pick_iff _ _ _).symm)
end IU821FO.Uniform
