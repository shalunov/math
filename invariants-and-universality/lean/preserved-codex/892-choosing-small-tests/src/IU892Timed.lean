import IU892SameModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
namespace IU892Transfer
open IU823FO Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def pad (a : Fn M) (n : N M) : Fn M := fun i => if i < n then a i else 0

theorem pad_def {a : Γ → Fn M} {n : Γ → N M} (ha : FnV A a) (hn : Num A n) :
    FnV A (fun t => pad (a t) (n t)) := by
  let i := Num.norm (V.last A)
  exact Num.cond (i.lt hn.up) (ha.up.call i) (Num.const 0)

theorem pad_inside {a : Fn M} (ha : Inside a) (n : N M) : Inside (pad a n) :=
  (pad_def (A:=base M) (FnV.fixed ha) (Num.const n)).internal M.empty

def key (first : Bool) (p q : Fn M) (n : N M) : N M :=
  if first then cp n (history p q n) else cp (cp n (history p q n)) (p n)

def opponent (first : Bool) (p q : Fn M) (n : N M) : Fn M :=
  if first then pad q n else pad p (S n)

theorem decode {p q p' q' : Fn M} {n m : N M}
    (hp : Inside p) (hq : Inside q) (hp' : Inside p') (hq' : Inside q')
    (first : Bool) (e : key first p q n = key first p' q' m) :
    n = m ∧ opponent first p q n = opponent first p' q' m := by
  cases first
  · obtain ⟨k,t⟩ := cp_inj (show cp (cp n (history p q n)) (p n) =
        cp (cp m (history p' q' m)) (p' m) from e)
    obtain ⟨rfl,h⟩ := cp_inj k
    refine ⟨rfl,?_⟩
    change pad p (S n) = pad p' (S n)
    funext i
    unfold pad
    split
    next hi =>
      rcases ltS.mp hi with rfl|lt
      · exact t
      · exact ((history_exact hp hq hp' hq' n).mp h i lt).1
    rfl
  · obtain ⟨rfl,h⟩ := cp_inj (show cp n (history p q n) = cp m (history p' q' m) from e)
    refine ⟨rfl,?_⟩
    change pad q n = pad q' n
    funext i
    unfold pad
    split
    next hi => exact ((history_exact hp hq hp' hq' n).mp h i hi).2
    rfl

def reply (first : Bool) (s : M.obj) (p q : Fn M) (n : N M) :=
  val M (read M s (graphOf (opponent first p q n))) n

def candidate (first : Bool) (s : M.obj) (k y : N M) :=
  ∃ a b : M.obj, ∃ n : N M, key first (val M a) (val M b) n = k ∧
    reply first s (val M a) (val M b) n = y

def timed (first : Bool) (s : M.obj) : Fn M :=
  fun k => pick 0 (candidate first s k)

theorem timed_inside (first : Bool) (s : M.obj) : Inside (timed (M:=M) first s) := by
  apply graph_exists
  unfold timed
  apply Num.pick
  unfold candidate
  apply D.ex; apply D.ex; apply D.exN
  apply D.and
  · cases first <;> simp only [key,Bool.false_eq_true,ite_true,ite_false] <;> fpure
  · unfold reply
    apply Num.eq
    · apply Num.val
      · apply V.rd
        · apply V.const
        · apply FnV.graph
          cases first <;> simp only [opponent,Bool.false_eq_true,ite_true,ite_false] <;>
            apply pad_def <;> fpure
      · fpure
    · fpure

theorem invalid_key (first : Bool) (s : M.obj) (k : N M)
    (h : ¬ ∃ p q : Fn M, Inside p ∧ Inside q ∧ ∃ n, key first p q n = k) :
    timed first s k = 0 := by
  unfold timed pick
  split
  next hex =>
    obtain ⟨_,⟨a,b,n,e,_⟩,_⟩ := hex
    exact (h ⟨_,_,fnVal M a,fnVal M b,n,e⟩).elim
  rfl

theorem timed_read (first : Bool) (s : M.obj) {p q : Fn M}
    (hp : Inside p) (hq : Inside q) (n : N M) :
    timed first s (key first p q n) = reply first s p q n := by
  apply pick_spec
  · obtain ⟨a,rfl⟩ := hp.repr
    obtain ⟨b,rfl⟩ := hq.repr
    exact ⟨a,b,n,rfl,rfl⟩
  · rintro y ⟨a,b,j,e,rfl⟩
    obtain ⟨rfl,k⟩ := decode (fnVal M a) (fnVal M b) hp hq first e
    unfold reply
    rw [k]

#print axioms timed_read
#print axioms timed_inside
end IU892Transfer
