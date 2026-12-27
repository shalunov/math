import IU225Watch
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Avoid
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

open Watch
variable {x y z : M.obj} {n m b : N M} {Γ : Type u} {A : Ctx M Γ}
variable (w v : Watch M)
def Width (b m : N M) :=
  two M ≤ b ∧ ∀ i, i < m → w.len i ≤ b ∧ v.len i ≤ b
def Safe (x : M.obj) (n : N M) :=
  ∀ j : N M, ∃ m b, j < m ∧ Width w v b m ∧
    plus (w.book x n b m) (v.book x n b m) ≤ powTwo (cut b 1)

theorem safeD {s : Γ → M.obj} {i : Γ → N M} (h : V A s) (u : Num A i) :
    D A (fun t => Safe w v (s t) (i t)) := by
  unfold Safe Width len powTwo; funds

theorem agreeD {s t : Γ → M.obj} {i : Γ → N M} (h : V A s) (g : V A t) (u : Num A i) :
    D A (fun a => Agree (s a) (t a) (i a)) := by
  unfold Agree Has; fd
syntax "fundD" : tactic
macro_rules
 | `(tactic| fundD) => `(tactic| repeat' first
    | with_reducible apply safeD | with_reducible apply agreeD | fo4)

variable {w v}
theorem Safe.agree (h : Safe w v x n) (u : Agree x y n) : Safe w v y n := by
  intro j
  obtain ⟨m,b,p,q,l⟩ := h j
  exact ⟨m,b,p,q,by rw [← w.book_eq u,← v.book_eq u]; exact l⟩

theorem Safe.child (h : Safe w v x n) (u : Agree x y n) (k : Agree x z n)
    (r : ¬ Has y n) (s : Has z n) (bad : ¬ Safe w v y (S n)) : Safe w v z (S n) := by
  have t : ∃ i : N M, ¬ ∃ m b, i < m ∧ Width w v b m ∧
      plus (w.book y (S n) b m) (v.book y (S n) b m) ≤ powTwo (cut b 1) :=
    Classical.not_forall.mp bad
  obtain ⟨i,a⟩ := t
  intro j
  obtain ⟨m,b,f,q,l⟩ := h (plus i j)
  refine ⟨m,b,llt (leQ _ _) f,q,?_⟩
  have gt := (split_lt (powTwo (cut b 1))
      (plus (w.book y (S n) b m) (v.book y (S n) b m))).resolve_right
    (fun d => a ⟨m,b,llt (leP _ _) f,q,d⟩)
  rcases total (plus (w.book z (S n) b m) (v.book z (S n) b m)) (powTwo (cut b 1)) with d|d
  · exact d
  have e := strict gt (le_of_lt d)
  rw [tw_add,w.book_split u k r s,v.book_split u k r s] at e
  have p := tmon l
  unfold twice at p
  rw [tw_add] at p
  exact (nlt p e).elim

theorem extension (x : M.obj) (n : N M) (P : Prop) :
    ∃ y, Agree x y n ∧ (Has y n ↔ P) := by
  by_cases t : P
  · have d := collect_spec (M:=M) (P:=fun i => Has x i ∨ i = n) (by unfold Has; fd)
    exact ⟨_,fun i hi => ((d i).trans (or_iff_left (ne_of_lt hi))).symm,
      ⟨fun _ => t,fun _ => (d _).mpr (.inr rfl)⟩⟩
  · have d := collect_spec (M:=M) (P:=fun i => Has x i ∧ i ≠ n) (by unfold Has; fd)
    exact ⟨_,fun i hi => ((d i).trans (and_iff_left (ne_of_lt hi))).symm,
      ⟨fun a => (((d _).mp a).2 rfl).elim,fun a => (t a).elim⟩⟩

variable (w v)
/-- Choose zero if that extension retains the common budget. -/
def ChooseOne (x : M.obj) (n : N M) :=
  ∀ y, Agree x y n → ¬ Has y n → ¬ Safe w v y (S n)
def Path (x : M.obj) (n : N M) :=
  ∀ i, i < n → (Has x i ↔ ChooseOne w v x i)
theorem pathD {s : Γ → M.obj} {i : Γ → N M} (h : V A s) (u : Num A i) :
    D A (fun t => Path w v (s t) (i t)) := by
  unfold Path ChooseOne Has; fundD
theorem prefer (e : Agree x y n) : ChooseOne w v x n ↔ ChooseOne w v y n :=
  ⟨fun h z k => h z (fun i hi => (e i hi).trans (k i hi)),
   fun h z k => h z (fun i hi => (e i hi).symm.trans (k i hi))⟩

theorem paths (n : N M) : ∃ x, Path w v x n := by
  apply D.ind (r:=fun n => ∃ x, Path w v x n) _ _ _ n
  · apply D.ex; apply pathD <;> fd
  · exact ⟨M.empty,fun i h => (lt0 _ h).elim⟩
  rintro i ⟨x,h⟩
  obtain ⟨y,k,t⟩ := extension x i (ChooseOne w v x i)
  refine ⟨y,fun j hj => ?_⟩
  rcases ltS.mp hj with rfl|u
  · exact t.trans (prefer w v k)
  · exact (k j u).symm.trans ((h j u).trans (prefer w v (fun _ l => k _ (trans l u))))

theorem coincide {a c : N M} (f : Path w v x a) (g : Path w v y c)
    (l : n ≤ a) (k : n ≤ c) : Agree x y n := by
  apply D.ind (r:=fun n => n ≤ a → n ≤ c → Agree x y n) _ _ _ n l k
  · fundD
  · exact fun _ _ i e => (lt0 i e).elim
  intro i ih r s j hj
  have u := ih (.inr (Sle.mp r)) (.inr (Sle.mp s))
  rcases ltS.mp hj with rfl|h
  · exact (f _ (Sle.mp r)).trans ((prefer w v u).trans (g _ (Sle.mp s)).symm)
  · exact u _ h

theorem choosePath : ∃ r : Real M, ∀ i : N M, Has r.v i ↔ ChooseOne w v r.v i := by
  let P := fun i => ∃ x, Path w v x (S i) ∧ Has x i
  have d : D (base M) (fun z => P (asN M z)) := by
    unfold P Has; apply D.ex; apply D.and
    · apply pathD <;> fd
    · fd
  obtain ⟨b,h⟩ := sep M.omega d
  let r : Real M := ⟨b,fun _ e => ((h _).mp e).1⟩
  have e (i : N M) : Has r.v i ↔ P i :=
    (h _).trans (by rw [asN_v,and_iff_right i.ok])
  have t (n) (x) (p : Path w v x (S n)) : Agree r.v x (S n) := by
    intro i hi
    rw [e]
    constructor
    · rintro ⟨y,u,k⟩
      exact (coincide w v u p (refl _) (Sle.mpr hi) i (IU823FO.next _)).mp k
    · exact fun k => ⟨x,fun _ a => p _ (tll a (Sle.mpr hi)),k⟩
  refine ⟨r,fun i => ?_⟩
  obtain ⟨x,p⟩ := paths w v (S i)
  have a := t i x p
  exact (a i (IU823FO.next i)).trans ((p i (IU823FO.next i)).trans (prefer w v a.short).symm)

theorem chooseSafe (root : ∀ x, Safe w v x 0) : ∃ r : Real M, ∀ n, Safe w v r.v n := by
  obtain ⟨r,h⟩ := choosePath w v
  refine ⟨r,fun n => ?_⟩
  apply D.ind (r:=fun n => Safe w v r.v n) _ (root _) _ n
  · fundD
  intro i ih
  by_cases a : Has r.v i
  · obtain ⟨y,t,d⟩ := extension r.v i False
    have z : ¬ Has y i := d.mp
    exact ih.child t (fun _ _ => Iff.rfl) z a ((h i).mp a y t z)
  have k := Classical.not_forall.mp (mt (h i).mpr a)
  obtain ⟨y,p⟩ := k
  have u := Classical.byContradiction (fun b => p (fun l => (b l).elim))
  have z : ¬ Has y i := fun b => p (fun _ t => (t b).elim)
  have ysafe : Safe w v y (S i) := Classical.byContradiction (fun b => p (fun _ _ => b))
  apply ysafe.agree
  intro j hj
  rcases ltS.mp hj with rfl|l
  · exact iff_of_false z a
  · exact (show Agree r.v y i from u).symm _ l
end IU225.Avoid
