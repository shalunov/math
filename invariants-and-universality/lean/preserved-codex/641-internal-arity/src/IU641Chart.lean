import IU641Stage
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def Square (M : Model.{u}) (x y : M.obj) (k : N M) :=
  ∀ r d, r < k → d < k → (digit M x r d ↔ digit M y r d)

def ContinuousOnGrid (M : Model.{u}) (F : M.obj) :=
  ∀ x, M.mem x (grid M) → ∀ k : N M, ∃ m : N M,
    ∀ y, M.mem y (grid M) → Square M x y m → Square M (read M F x) (read M F y) k

structure Chart (M : Model.{u}) (F s A : M.obj) : Prop where
  graph : GraphOn M F (grid M) (grid M)
  target : ∀ x, M.mem x (grid M) → M.mem (cls1 M (read M F x)) A
  cont : ContinuousOnGrid M F
  inc : ∀ i j, i < j → val M s i < val M s j
  tail : ∀ x y, M.mem x (grid M) → M.mem y (grid M) → ∀ n : N M,
    (∀ r : N M, n < r → read M x r.v = read M y r.v) →
    ∀ r : N M, val M s n < r → read M (read M F x) r.v = read M (read M F y) r.v
  keep : ∀ x y, M.mem x (grid M) → M.mem y (grid M) → ∀ n : N M,
    (∀ r : N M, r ≠ n → read M x r.v = read M y r.v) → read M x n.v ≠ read M y n.v →
    read M (read M F x) (val M s n).v ≠ read M (read M F y) (val M s n).v
  reflects : ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
    E1 M (read M F x) (read M F y) → E1 M x y

theorem Chart.large {F s B : M.obj} (c : Chart M F s B) (n : N M) : n ≤ val M s n := by
  apply D.ind (r:=fun m => m ≤ val M s m) _ (zle _) _ n
  · fo
  exact fun i e => Sle.mpr (llt e (c.inc i _ (next _)))

def output (M : Model.{u}) (F W : M.obj) (n w i : N M) :=
  read M F (start M W n w i)

theorem outV (F W : M.obj) {n w i : Γ → N M} (hn : Num A n) (hw : Num A w) (hi : Num A i) :
    V A (fun a => output M F W (n a) (w a) (i a)) :=
  (V.const F).rd (startV W hn hw hi)

def Vary (M : Model.{u}) (F W : M.obj) (n w r d : N M) :=
  ∃ i j, i < threeN M ∧ j < threeN M ∧
    ¬ (digit M (output M F W n w i) r d ↔ digit M (output M F W n w j) r d)

def Controls (M : Model.{u}) (F W : M.obj) (n w b : N M) :=
  ∀ r d, Vary M F W n w r d → ∃ e, e < b ∧ Vary M F W n w r e

def ceiling (M : Model.{u}) (F W : M.obj) (n w : N M) :=
  pick 0 (IsFirst (Controls M F W n w))

theorem varyD (F W : M.obj) {n w r d : Γ → N M}
    (hn : Num A n) (hw : Num A w) (hr : Num A r) (hd : Num A d) :
    D A (fun a => Vary M F W (n a) (w a) (r a) (d a)) := by
  unfold Vary digit
  repeat' first | with_reducible apply outV | fo1

theorem controlsD (F W : M.obj) {n w b : Γ → N M}
    (hn : Num A n) (hw : Num A w) (hb : Num A b) :
    D A (fun a => Controls M F W (n a) (w a) (b a)) := by
  unfold Controls
  repeat' first | with_reducible apply varyD | fo1

theorem ceilingN (F W : M.obj) {n w : Γ → N M} (hn : Num A n) (hw : Num A w) :
    Num A (fun a => ceiling M F W (n a) (w a)) := by
  unfold ceiling
  apply Num.pick
  unfold IsFirst
  repeat' first | with_reducible apply controlsD | fo1

variable {F s B : M.obj}

theorem Chart.silent (c : Chart M F s B) (W : M.obj) (n w i j r : N M)
    (h : val M s n ≤ r) :
    read M (output M F W n w i) r.v = read M (output M F W n w j) r.v := by
  rcases casesN n with rfl|⟨k,rfl⟩
  · have e : start M W 0 w i = start M W 0 w j := by
      apply grid_ext (startGrid _ _ _ _ _) (startGrid _ _ _ _ _)
      intro l
      rw [zero_after _ _ _ _ _ _ (zle _),zero_after _ _ _ _ _ _ (zle _)]
    unfold output
    rw [e]
  · apply c.tail _ _ (startGrid _ _ _ _ _) (startGrid _ _ _ _ _) k _ r (tll (c.inc _ _ (next _)) h)
    intro a ha
    rw [zero_after _ _ _ _ _ _ (Sle.mpr ha),zero_after _ _ _ _ _ _ (Sle.mpr ha)]

theorem Chart.bound (c : Chart M F s B) (W : M.obj) (n w : N M) :
    Controls M F W n w (ceiling M F W n w) := by
  let p (r d : N M) := (∃ e, Vary M F W n w r e) → Vary M F W n w r d
  obtain ⟨b,e⟩ := boundN (p:=p) (by
      intro Δ C i j hi hj
      unfold p
      repeat' first | with_reducible apply varyD | fo1)
    (val M s n) (fun r _ => by
      by_cases hr : ∃ d, Vary M F W n w r d
      · obtain ⟨m,t⟩ := hr
        exact ⟨m,fun _ => t⟩
      · exact ⟨0,fun k => (hr k).elim⟩)
  have cb : Controls M F W n w (S b) := by
    intro r d h
    rcases split_lt r (val M s n) with l|l
    · obtain ⟨m,u,t⟩ := e r l
      exact ⟨m,ltS.mpr u,t ⟨d,h⟩⟩
    obtain ⟨i,j,_,_,ne⟩ := h
    unfold digit at ne
    rw [c.silent W n w i j r l] at ne
    exact (ne Iff.rfl).elim
  obtain ⟨k,hk⟩ := first_exists (p:=Controls M F W n w)
    (by apply controlsD <;> fo) ⟨S b,cb⟩
  unfold ceiling
  rw [pick_spec hk (fun _ a => first_unique a hk)]
  exact hk.1

def Preserves (M : Model.{u}) (F W : M.obj) (n w m : N M) :=
  ∀ i r d, d < ceiling M F W n w →
    (digit M (output M F W n w i) r d ↔ digit M (output M F W (S n) (cp m w) i) r d)

theorem Chart.preserve (c : Chart M F s B) (W : M.obj) (n w : N M) :
    ∃ m, Preserves M F W n w m := by
  let a := val M W n
  let p := S (plus (val M s n) (ceiling M F W n w))
  obtain ⟨m,h⟩ := c.cont _ (startGrid M W n w a) p
  refine ⟨m,?_⟩
  intro i r d l
  by_cases q : val M W n = i
  · subst i
    rcases split_lt (val M s n) r with g|g
    · have e := c.tail _ _ (startGrid M W n w a) (startGrid M W (S n) (cp m w) a) n
        (fun j hj => by rw [read_step,ite_eq_right (fun t => ne_of_lt hj t.1.symm)]) r g
      unfold digit output
      rw [e]
    apply h _ (startGrid M W (S n) (cp m w) a) _ r d
      (ltS.mpr (ll g (leP _ _))) (ltS.mpr (ll (le_of_lt l) (leQ _ _)))
    intro j t _ ht
    unfold digit
    rw [read_step]
    split
    next u =>
      subst_vars
      rw [zero_after _ _ _ _ _ _ (by rw [u.1]; exact refl _)]
      exact iff_of_false (M.empty_spec _) (fun e => ne_of_lt ht
        (N.ext (((M.pair_spec _ _ _).mp e).elim id id)))
    next => rfl
  · unfold digit output
    rw [unaltered M W q]

end IU641.FO
