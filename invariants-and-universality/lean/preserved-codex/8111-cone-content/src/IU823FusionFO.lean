import IU823Runs
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
namespace Fusion
variable {s v : Fn M}

def idx (n H k b : N M) := cp n (cp H (cp k b))
def pad (w b : N M) := cp (put w 0) b
def growAt (s : Fn M) (j w : N M) :=
  let n := lo j
  let H := lo (hi j)
  let b := hi (hi (hi j))
  let a := s (cp n H)
  let G := cp H (cp a (pad w b))
  put (put w 0) (s (cp (S n) G))
def pool (s : Fn M) := iter (put 0 (s (cp 0 0))) (growAt s)
def move (s : Fn M) (n H k b : N M) := pad (pool s (idx n H k b)) b

theorem pool_num {t : Γ → Fn M} (ht : FnV A t) (d : Num A i) :
    Num A (fun a => pool (t a) (i a)) := by
  obtain ⟨_,_,rfl⟩ := ht.repr; unfold pool growAt pad; fpure
theorem pool_in (hs : Inside s) : Inside (pool s) :=
  graph_exists (pool_num (FnV.fixed hs) (by fd))

theorem growStep (hs : Inside s) : Step (growAt s) := by
  obtain ⟨_,rfl⟩ := hs.repr
  intro Γ A i j a b; unfold growAt pad; fpure

theorem initial (hs : Inside s) : pool s 0 = put 0 (s (cp 0 0)) := iter_zero _ (growStep hs)
theorem pool_s (hs : Inside s) (j : N M) : pool s (S j) = growAt s j (pool s j) :=
  iter_succ _ (growStep hs) _
theorem chain (hs : Inside s) : Chain (pool s) := by
  refine ⟨pool_in hs,fun i => ?_,fun i => ?_⟩ <;> rw [pool_s hs]
  · exact trans (grow _ _) (grow _ _)
  · exact (prePut _ _).trans (prePut _ _)
theorem delay (n H k b : N M) : k ≤ idx n H k b :=
  ll (cpL _ _) (ll (cpR _ _) (cpR _ _))

theorem task (hs : Inside s) {w k : N M} (h : Pre w (pool s k))
    (n H b : N M) :
    put (put w (lo (move s n H k b)))
      (s (cp (S n) (cp H (cp (s (cp n H)) (move s n H k b))))) =
    pool s (S (idx n H k b)) := by
  rw [pool_s hs]
  have p := h.trans ((chain hs).mono (delay n H k b))
  unfold move pad
  rw [lo_cp,put_pad p]
  simp only [growAt,idx,pad,lo_cp,hi_cp]

def common (s : Fn M) := tape (lim (pool s))
theorem limitIn (hs : Inside s) : Inside (lim (pool s)) := by
  obtain ⟨_,e⟩ := (pool_in hs).repr
  unfold lim; rw [e]; apply graph_exists; fpure

def advance (s v : Fn M) (n u : N M) :=
  let H := lo u
  let k := hi u
  let a := s (cp n H)
  let b := move s n H k (v n)
  cp (cp H (cp a b)) (lo (pool s (S (idx n H k (v n)))))
def state (s v : Fn M) := iter (cp 0 (lo (pool s 0))) (advance s v)
def hist (s v : Fn M) (n : N M) := lo (state s v n)
def len (s v : Fn M) (n : N M) := hi (state s v n)
def first (s v : Fn M) (n : N M) := s (cp n (hist s v n))
def second (s v : Fn M) (n : N M) := move s n (hist s v n) (len s v n) (v n)
def index (s v : Fn M) (n : N M) := idx n (hist s v n) (len s v n) (v n)
def cur (s v : Fn M) (n : N M) := put (word (first s v) (second s v) n) (first s v n)

theorem advStep (hs : Inside s) (hv : Inside v) : Step (advance s v) := by
  intro Γ A i j d e
  obtain ⟨_,rfl⟩ := hs.repr
  obtain ⟨_,rfl⟩ := hv.repr
  unfold advance move pad idx
  repeat' first | with_reducible apply pool_num | fo7
theorem state_in (hs : Inside s) (hv : Inside v) : Inside (state s v) := by
  apply graph_exists
  unfold state
  exact Num.iter (s:=fun _ => advance s v) (Num.const (cp 0 (lo (pool s 0)))) (Num.norm (V.root M))
    (advStep hs hv (Num.norm (V.last _).up) (Num.norm (V.last _)))
theorem hist_in (hs : Inside s) (hv : Inside v) : Inside (hist s v) :=
  (Computes.self (state_in hs hv)).left.1
theorem len_in (hs : Inside s) (hv : Inside v) : Inside (len s v) :=
  (Computes.self (state_in hs hv)).right.1
theorem first_in (hs : Inside s) (hv : Inside v) : Inside (first s v) := by
  obtain ⟨_,e⟩ := (hist_in hs hv).repr
  unfold first; rw [e,← hs.graph.fun_eq]; apply graph_exists; fd
theorem second_in (hs : Inside s) (hv : Inside v) : Inside (second s v) := by
  obtain ⟨_,e⟩ := (hist_in hs hv).repr
  obtain ⟨_,d⟩ := (len_in hs hv).repr
  obtain ⟨_,f⟩ := (pool_in hs).repr
  unfold second move pad idx
  rw [e,d,f,← hv.graph.fun_eq]; apply graph_exists; fw
theorem cur_in (hs : Inside s) (hv : Inside v) : Inside (cur s v) := by
  have a := first_in hs hv
  have b := second_in hs hv
  unfold cur; rw [← a.graph.fun_eq,← b.graph.fun_eq]; apply graph_exists; fpure

theorem state_zero (hs : Inside s) (hv : Inside v) :
    state s v 0 = cp 0 (lo (pool s 0)) := iter_zero _ (advStep hs hv)
theorem h0 (hs : Inside s) (hv : Inside v) : hist s v 0 = 0 := by
  rw [hist,state_zero hs hv,lo_cp]
theorem next_state (hs : Inside s) (hv : Inside v) (n : N M) :
    state s v (S n) = cp (cp (hist s v n) (cp (first s v n) (second s v n)))
      (lo (pool s (S (index s v n)))) :=
  iter_succ _ (advStep hs hv) _
theorem hist_succ (hs : Inside s) (hv : Inside v) (n : N M) :
    hist s v (S n) = cp (hist s v n) (cp (first s v n) (second s v n)) := by
  rw [hist,next_state hs hv,lo_cp]
theorem follows (hs : Inside s) (hv : Inside v) (n : N M) :
    first s v n = s (cp n (history (first s v) (second s v) n)) := by
  rw [hist_calc (first_in hs hv) (second_in hs hv) (hist_in hs hv)
    (h0 hs hv) (hist_succ hs hv)]
  rfl
end Fusion
end IU823FO
