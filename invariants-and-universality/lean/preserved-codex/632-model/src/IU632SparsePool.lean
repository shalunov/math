import IU632Bound

/-! Between two variable bits, extend a common word for every bounded
history key and every possible binary prefix at this stage. -/
open IU16410 IU823FO
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ.Sparse
open Classical
universe u
variable {M : Model.{u}} {s : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {l a c k n : Γ → N M}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def splice (l u w : N M) :=
  tab (lo w) (fun j => if j < l then look u j else look w j)

def extend (s : Fn M) (l c w : N M) :=
  put w (lo (s (cp (lo c) (splice l (hi c) w))))

def stage (s : Fn M) (a : N M) := iter (put a 0) (extend s (S (lo a)))
def update (s : Fn M) (n a : N M) :=
  stage s a (S (cp n (bound (S (lo a)))))
def pool (s : Fn M) := iter 0 (update s)

theorem num_splice (hl : Num A l) (hc : Num A c) (ha : Num A a) :
    Num A (fun t => splice (l t) (c t) (a t)) := by
  apply Num.tab ha.lo
  unfold FnV
  fw

theorem num_extend (hs : Inside s) (hl : Num A l) (hc : Num A c) (ha : Num A a) :
    Num A (fun t => extend s (l t) (c t) (a t)) :=
  ha.put ((FnV.fixed hs).call (hc.lo.cp (num_splice hl hc.hi ha))).lo

theorem num_stage (hs : Inside s) (ha : Num A a) (hc : Num A c) :
    Num A (fun t => stage s (a t) (c t)) :=
  Num.iter (s:=fun t => extend s (S (lo (a t)))) (ha.put (Num.const _)) hc
    (num_extend hs ha.lo.s.up.up (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem num_update (hs : Inside s) (hn : Num A n) (ha : Num A a) :
    Num A (fun t => update s (n t) (a t)) :=
  num_stage hs ha (hn.cp (num_bound ha.lo.s)).s

theorem num_pool (hs : Inside s) (hn : Num A n) : Num A (fun t => pool s (n t)) :=
  Num.iter (s:=fun _ => update s) (Num.const _) hn
    (num_update hs (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem extend_step (hs : Inside s) (l : N M) : Step (extend s l) :=
  fun h k => num_extend hs (Num.const _) h k

theorem stage_chain (hs : Inside s) (a : N M) : Chain (stage s a) := by
  refine ⟨graph_exists (num_stage hs (Num.const _) (Num.norm (V.root M))), ?_, ?_⟩
  · intro j
    unfold stage
    rw [iter_succ _ (extend_step hs _)]
    exact grow _ _
  · intro j
    unfold stage
    rw [iter_succ _ (extend_step hs _)]
    exact prePut _ _

theorem pool_s (hs : Inside s) (n : N M) :
    pool s (S n) = update s n (pool s n) :=
  iter_succ _ (fun h k => num_update hs h k) _

theorem stage_before (hs : Inside s) (a j : N M) : Pre (put a 0) (stage s a j) := by
  have h := (stage_chain hs a).mono (zle j)
  rwa [stage, iter_zero _ (extend_step hs _)] at h

theorem pool_chain (hs : Inside s) : Chain (pool s) := by
  refine ⟨graph_exists (num_pool hs (Num.norm (V.root M))), ?_, ?_⟩
  · intro n
    rw [pool_s hs, update]
    exact tll (grow _ _) (stage_before hs _ _).1
  · intro n
    rw [pool_s hs, update]
    exact (prePut _ _).trans (stage_before hs _ _)

def length (s : Fn M) (n : N M) := S (lo (pool s n))
def playAt (s : Fn M) (k n u : N M) :=
  splice (length s n) u (stage s (pool s n) (cp k u))
def move (s : Fn M) (x : Real M) (k n : N M) :=
  playAt s k n (tab (length s n) (bit x))

theorem num_move {x : Γ → Real M} (hs : Inside s) (hx : RV A x)
    (hk : Num A k) (hn : Num A n) : Num A (fun t => move s (x t) (k t) (n t)) := by
  have ha := num_pool hs hn
  have hu := ha.lo.s.tab hx.bit
  exact num_splice ha.lo.s hu (num_stage hs ha (hk.cp hu))

theorem task_pre (hs : Inside s) {k n u : N M} (hk : k ≤ n)
    (hu : u ≤ bound (length s n)) :
    Pre (put (stage s (pool s n) (cp k u)) (lo (s (cp k (playAt s k n u)))))
      (pool s (S n)) := by
  rw [pool_s hs]
  have h := (stage_chain hs (pool s n)).mono (monoS (cp_mono hk hu))
  have e : stage s (pool s n) (S (cp k u)) =
      put (stage s (pool s n) (cp k u)) (lo (s (cp k (playAt s k n u)))) := by
    unfold stage
    rw [iter_succ _ (extend_step hs _)]
    simp only [extend, lo_cp, hi_cp]
    rfl
  rw [e] at h
  exact h

def Fits (s : Fn M) (x : Real M) := ∀ n j,
  lo (pool s n) < j → j < lo (pool s (S n)) → bit x j = bool (look (pool s (S n)) j)
def Matches (x : Real M) (a : N M) := ∀ i, i < lo a → bit x i = bool (look a i)

/-- A prefix already played is preserved. Until the end of the strategy's
response all new positions agree with the selected sparse real. -/
theorem task (hs : Inside s) {x : Real M} (hx : Fits s x) {a k n : N M}
    (ha : Matches x a) (hk : k ≤ n) (hm : lo a ≤ n) :
    Matches x (put (put a (move s x k n)) (lo (s (cp k (move s x k n))))) := by
  let l := length s n
  let u := tab l (bit x)
  let w := stage s (pool s n) (cp k u)
  let t := move s x k n
  let v := lo (s (cp k t))
  have pr : Pre (put w v) (pool s (S n)) := task_pre hs hk (bound_tab x _)
  have init : lo (pool s n) < lo w :=
    tll (grow _ _) (stage_before hs _ _).1
  have len : lo t = lo w := lo_tab _ _
  have lt : lo a < lo t := by
    rw [len]
    exact llt (ll hm ((pool_chain hs).size n)) init
  have e : lo (put a t) = lo w := by rw [size_put, stop, ite_eq_left lt, len]
  have e' : lo (put (put a t) v) = lo (put w v) := by
    rw [size_put, size_put]
    unfold stop
    rw [e]
  intro j hj
  change j < lo (put (put a t) v) at hj
  have h : j < lo (put w v) := e' ▸ hj
  have tail (late : lo (pool s n) < j) : bit x j = bool (look (put w v) j) := by
    rw [pr.2 j h]
    exact hx _ _ late (tll h pr.1)
  rw [look_put hj, e]
  by_cases jw : j < lo w
  · rw [ite_eq_left jw, look_put (w:=a) (t:=t) (e.symm ▸ jw)]
    split
    · exact ha _ (by assumption)
    · have ht : look t j = if j < l then look u j else look w j :=
        look_tab (a:=fun i => if i < l then look u i else look w i)
          (graph_exists (by fw)) jw
      rw [ht]
      split
      next early => rw [show look u j = bit x j from look_tab (bitIn x) early, bit_bool]
      next late =>
        have jg := (split_lt j l).resolve_left late
        rw [tail (Sle.mp jg), look_put h, ite_eq_left jw]
  · have jg := (split_lt j (lo w)).resolve_left jw
    rw [ite_eq_right jw, tail (tll init jg), look_put h, ite_eq_right jw]

end InvariantsUniversality.Chapter6.InternalJ.Sparse
