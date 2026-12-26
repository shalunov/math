import IU641Chart
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def bitPlace (M : Model.{u}) (F W : M.obj) (n w : N M) :=
  pick 0 (IsFirst (Preserves M F W n w))
def advance (M : Model.{u}) (F W : M.obj) (n w : N M) :=
  cp (bitPlace M F W n w) w

theorem preserveD (F W : M.obj) {n w m : Γ → N M} (hn : Num A n) (hw : Num A w)
    (hm : Num A m) : D A (fun a => Preserves M F W (n a) (w a) (m a)) := by
  unfold Preserves digit
  repeat' first | with_reducible apply ceilingN | with_reducible apply outV | fo2

theorem placeN (F W : M.obj) {n w : Γ → N M} (hn : Num A n) (hw : Num A w) :
    Num A (fun a => bitPlace M F W (n a) (w a)) := by
  unfold bitPlace
  apply Num.pick
  unfold IsFirst
  repeat' first | with_reducible apply preserveD | fo1

theorem advStep (M : Model.{u}) (F W : M.obj) : Step (advance M F W) :=
  fun i j => (placeN F W i j).cp j

theorem stackN (K : M.obj) {n : Γ → N M} (hn : Num A n) :
    Num A (fun a => stack (val M K) (n a)) := by
  apply Num.iter (s:=fun _ i w => cp (val M K i) w) (Num.const _) hn
  fd

def Schedule (M : Model.{u}) (F W K : M.obj) :=
  ∀ n, Preserves M F W n (stack (val M K) n) (val M K n)

variable {F s B W K : M.obj}

theorem Chart.schedule (c : Chart M F s B) (W : M.obj) : ∃ K, Schedule M F W K := by
  let f := iter 0 (advance M F W)
  have t {Δ : Type u} {C : Ctx M Δ} {j : Δ → N M} (d : Num C j) :
      Num C (fun a => f (j a)) := by
    apply Num.iter (s:=fun _ => advance M F W) (Num.const _) d
    apply advStep <;> fo
  obtain ⟨K,e⟩ := graph_exists (t:=fun i => bitPlace M F W i (f i))
    (placeN F W (Num.norm (V.root M)) (t (Num.norm (V.root M))))
  have eq (n) : stack (val M K) n = f n := by
    apply D.ind (r:=fun n => stack (val M K) n = f n) _ _ _ n
    · apply Num.eq <;> first | apply stackN <;> fo | apply t <;> fo
    · unfold stack f
      rw [iter_zero _ (advStep M F W),iter_zero _ (s:=fun i w => cp (val M K i) w)
        (by intro Δ C i j h g; fd)]
    intro i ih
    rw [stack_s (fnVal _ _),ih,e.val_eq]
    exact (iter_succ _ (advStep M F W) i).symm
  refine ⟨K,?_⟩
  intro n
  rw [eq n,e.val_eq]
  obtain ⟨m,h⟩ := first_exists (p:=Preserves M F W n (f n))
    (by apply preserveD <;> fo) (c.preserve _ _ _)
  unfold bitPlace
  rw [pick_spec h (fun _ g => first_unique g h)]
  exact h.1

def edge (M : Model.{u}) (F W K : M.obj) (n : N M) :=
  ceiling M F W n (stack (val M K) n)
def viewAt (M : Model.{u}) (F W K : M.obj) (n i : N M) :=
  output M F W n (stack (val M K) n) i

theorem edgeN (F W K : M.obj) {n : Γ → N M} (h : Num A n) :
    Num A (fun a => edge M F W K (n a)) := ceilingN _ _ h (stackN _ h)

theorem viewV (F W K : M.obj) {n i : Γ → N M} (h : Num A n) (l : Num A i) :
    V A (fun a => viewAt M F W K (n a) (i a)) := outV _ _ h (stackN _ h) l

theorem Schedule.step (p : Schedule M F W K) (n i r d : N M) (l : d < edge M F W K n) :
    digit M (viewAt M F W K n i) r d ↔ digit M (viewAt M F W K (S n) i) r d := by
  unfold viewAt
  rw [stack_s (fnVal M K)]
  exact p n i r d l

theorem staticRow (M : Model.{u}) (F W K : M.obj) (n i : N M) (h : val M W n ≠ i) :
    viewAt M F W K (S n) i = viewAt M F W K n i := by
  unfold viewAt output
  rw [stack_s (fnVal M K),unaltered M W h]

theorem real_disagreement {x y : M.obj} (hx : M.mem x (cantor M))
    (hy : M.mem y (cantor M)) (e : x ≠ y) :
    ∃ d : N M, ¬ (M.mem d.v x ↔ M.mem d.v y) := by
  apply Classical.byContradiction
  intro no
  apply e
  apply M.ext
  intro z
  by_cases h : M.mem z M.omega
  · exact Classical.byContradiction fun a => no ⟨⟨z,h⟩,a⟩
  exact iff_of_false (fun a => h ((M.power_spec _ _).mp hx _ a))
    (fun a => h ((M.power_spec _ _).mp hy _ a))

theorem retained (c : Chart M F s B) (w : Legal M W) (K : M.obj) (n : N M) :
    ∃ d, Vary M F W (S n) (stack (val M K) (S n)) (val M s n) d := by
  let m := val M K n
  let u := stack (val M K) n
  let i := val M W n
  let j := val M W (S n)
  have h := c.keep _ _ (startGrid M W (S n) (cp m u) i) (startGrid M W n u i) n
    (fun r e => by rw [read_step,ite_eq_right (fun a => e a.1)]) (start_diff _ _ _ _ _)
  have ne : read M (viewAt M F W K (S n) i) (val M s n).v ≠
      read M (viewAt M F W K (S n) j) (val M s n).v := by
    rw [staticRow _ _ _ _ _ _ (w.2 n)]
    unfold viewAt
    rw [stack_s (fnVal M K),← c.silent W n _ i j _ (refl _)]
    exact h
  have mem (a) : M.mem (read M (viewAt M F W K (S n) a) (val M s n).v) (cantor M) :=
    ((space_spec _ _ _).mp (c.graph.2 _ (startGrid _ _ _ _ _))).2 _
  obtain ⟨d,hd⟩ := real_disagreement (mem i) (mem j) ne
  exact ⟨d,i,j,w.1 n,w.1 (S n),hd⟩

theorem fresh (c : Chart M F s B) (w : Legal M W) (p : Schedule M F W K) (n : N M) :
    ∃ d, edge M F W K n ≤ d ∧ d < edge M F W K (S n) ∧
      IsFirst (Vary M F W (S n) (stack (val M K) (S n)) (val M s n)) d := by
  obtain ⟨d,h⟩ := first_exists (p:=Vary M F W (S n) (stack (val M K) (S n)) (val M s n))
    (by apply varyD <;> fo) (retained c w K n)
  refine ⟨d,?_,?_,h⟩
  · rcases total (edge M F W K n) d with g|g
    · exact g
    obtain ⟨i,j,_,_,ne⟩ := h.1
    apply False.elim
    apply ne
    apply (p.step n i _ _ g).symm.trans
    apply Iff.trans _ (p.step n j _ _ g)
    unfold digit viewAt
    rw [c.silent W n _ i j _ (refl _)]
  · obtain ⟨e,l,q⟩ := c.bound W _ _ _ _ h.1
    exact llt ((total d e).elim id (fun a => (h.2 _ a q).elim)) l

theorem edge_grows (c : Chart M F s B) (w : Legal M W) (p : Schedule M F W K) (n : N M) :
    edge M F W K n < edge M F W K (S n) := by
  obtain ⟨d,h,k,_⟩ := fresh c w p n
  exact llt h k

theorem edge_large (c : Chart M F s B) (w : Legal M W) (p : Schedule M F W K) (n : N M) :
    n ≤ edge M F W K n := by
  apply D.ind (r:=fun n => n ≤ edge M F W K n) _ (zle _) _ n
  · repeat' first | with_reducible apply edgeN | fo1
  exact fun i h => Sle.mpr (llt h (edge_grows c w p i))

end IU641.FO
