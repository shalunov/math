import IU641First
import IU641Records
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


/-- A real enumerates a sequence of open sets by basic words. Every
natural entry in a word is read as a Boolean (nonzero means true). -/
def DenseCode (M : Model.{u}) (r : M.obj) :=
  ∀ n w : N M, ∃ t, Pre w t ∧ M.mem (cp n t).v r

def Through (M : Model.{u}) (r y : M.obj) :=
  ∀ n : N M, ∃ t, M.mem (cp n t).v r ∧ ∀ i, i < lo t → (M.mem i.v y ↔ look t i ≠ 0)

def extendWord (M : Model.{u}) (x : M.obj) (w : N M) :=
  put w (tab (S (lo w)) (fun _ => if M.mem (lo w).v x then 0 else S 0))

theorem extendN (x : M.obj) {i : Γ → N M} (h : Num A i) :
    Num A (fun a => extendWord M x (i a)) := by
  apply Num.put h
  apply Num.tab h.lo.s
  unfold FnV
  fd

theorem flip (M : Model.{u}) (x : M.obj) (w : N M) :
    (look (extendWord M x w) (lo w) ≠ 0 ↔ ¬ M.mem (lo w).v x) := by
  unfold extendWord
  rw [look_put (grow _ _),ite_eq_right (ir _),
    look_tab (a:=fun _ => if M.mem (lo w).v x then 0 else S 0) (graph_exists (Num.const _)) (next _)]
  split
  next e => exact iff_of_false (fun h => h rfl) (fun h => h e)
  next e => exact iff_of_true (sn _) e

def seek (M : Model.{u}) (R : M.obj) (n w : N M) :=
  pick 0 (IsFirst (fun t => Pre w t ∧ M.mem (cp (hi n) t).v (arr M R (lo n))))

theorem seekN (R : M.obj) {n w : Γ → N M} (hn : Num A n) (hw : Num A w) :
    Num A (fun a => seek M R (n a) (w a)) := by
  unfold seek
  apply Num.pick
  unfold IsFirst arr
  repeat' first | with_reducible apply D.pre | fo2

def progress (M : Model.{u}) (R x : M.obj) (n w : N M) :=
  seek M R n (extendWord M x w)

theorem progress_step (M : Model.{u}) (R x : M.obj) : Step (progress M R x) :=
  fun hn hw => seekN R hn (extendN x hw)

theorem progress_spec {R : M.obj} (d : ∀ i, DenseCode M (arr M R i)) (x : M.obj) (n w : N M) :
    Pre (extendWord M x w) (progress M R x n w) ∧
    M.mem (cp (hi n) (progress M R x n w)).v (arr M R (lo n)) := by
  obtain ⟨t,h⟩ := first_exists
    (p:=fun t => Pre (extendWord M x w) t ∧ M.mem (cp (hi n) t).v (arr M R (lo n)))
    (by repeat' first | with_reducible apply D.pre | fo2) (d _ _ _)
  unfold progress seek
  rw [pick_spec h (fun _ g => first_unique g h)]
  exact h.1

/-- Simultaneous Baire intersection, with a point outside a specified
E₀-class. Growth and the limiting subset of ω are internal to M. -/
theorem baire_skip {R : M.obj} (d : ∀ i, DenseCode M (arr M R i)) (x : M.obj) :
    ∃ y, M.mem y (cantor M) ∧ ¬ E0 M x y ∧ ∀ i, Through M (arr M R i) y := by
  let a := iter 0 (progress M R x)
  have e (n : N M) : Pre (extendWord M x (a n)) (a (S n)) ∧
      M.mem (cp (hi n) (a (S n))).v (arr M R (lo n)) := by
    unfold a
    rw [iter_succ _ (progress_step M R x)]
    exact progress_spec d _ _ _
  have gr (n) : lo (a n) < lo (a (S n)) := tll (grow _ _) (e n).1.1
  have ac : Chain a := by
    refine ⟨graph_exists ?_,gr,fun n => (prePut _ _).trans (e n).1⟩
    apply Num.iter (s:=fun _ => progress M R x) (Num.const _) (Num.norm (V.root M))
    apply progress_step <;> fo
  obtain ⟨s,hs⟩ := ac.internal
  obtain ⟨y,h⟩ := sep M.omega (p:=fun z => lim (val M s) (asN M z) ≠ 0)
    (by unfold lim; repeat' first | with_reducible apply Num.look | fo2)
  have bit (i : N M) : M.mem i.v y ↔ lim a i ≠ 0 := by
    rw [h,and_iff_right i.ok,asN_v,hs.fun_eq]
  refine ⟨y,(M.power_spec _ _).mpr (fun z hz => ((h _).mp hz).1),?_,?_⟩
  · rintro ⟨n,l⟩
    have a' := (l _ (ac.size n)).trans (bit _)
    rw [ac.readout (gr n),← (e n).1.2 _ (grow _ _),flip] at a'
    have g := fun t => a'.mp t t
    exact g (a'.mpr g)
  · intro i n
    have t := (e (cp i n)).2
    rw [lo_cp,hi_cp] at t
    refine ⟨_,t,?_⟩
    intro j hj
    rw [bit,ac.readout hj]

end IU641.FO
