import IU823WordsFO

/-! Chan–Meehan, Facts 9.1 and 10.2.  Run-length compression of the
nonconstant columns, with every search and iteration on the model's omega. -/
noncomputable section
namespace IU823FO.TraceP
open Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z x' y' z' : Real M} {d e : Fn M} {i j k a : N M}
set_option maxHeartbeats 850000
set_option maxRecDepth 2500

def E0 (x y : Real M) := ∃ k, ∀ i, k ≤ i → bit x i = bit y i
def Apart (x y z : Real M) := ¬ E0 x y ∧ ¬ E0 x z ∧ ¬ E0 y z
def Tail (p q : Fn M) := ∃ r s, ∀ n, p (plus r n) = q (plus s n)

/-- Only a constant column receives this sentinel. -/
def skip (M : Model.{u}) : N M := S (S 1)
def disc (x y z : Real M) (i : N M) : N M :=
  if bit x i = bit y i then (if bit x i = bit z i then skip M else 0)
  else if bit x i = bit z i then 1 else S 1

def Hit (d : Fn M) (i a j : N M) := i ≤ j ∧ d j ≠ skip M ∧ d j ≠ a
def Live (d : Fn M) := ∀ i a, ∃ j, Hit d i a j
def Least (p : N M → Prop) (j : N M) := p j ∧ ∀ k, k < j → ¬ p k
def seek (d : Fn M) (i a : N M) := pick 0 (Least (Hit d i a))
def step (d : Fn M) (_ i : N M) := seek d (S i) (d i)
def times (d : Fn M) := iter (seek d 0 (skip M)) (step d)
def L (x y z : Real M) := times (disc x y z)
def P (x y z : Real M) (n : N M) := disc x y z (L x y z n)

theorem least_exists {p : N M → Prop}
    (dp : D (base M) (fun x => p (asN M x))) (hp : ∃ i, p i) : ∃ j, Least p j := by
  obtain ⟨s,hs⟩ := sep M.omega dp
  have mem (i : N M) : M.mem i.v s ↔ p i := by rw [hs,asN_v,and_iff_right i.ok]
  obtain ⟨i,hi⟩ := hp
  obtain ⟨x,hx,h⟩ := M.foundation s (fun eq => M.empty_spec i.v (eq ▸ (mem i).mpr hi))
  let j : N M := ⟨x,((hs x).mp hx).1⟩
  exact ⟨j,(mem j).mp hx,fun k lt hk => h k.v lt ((mem k).mpr hk)⟩

theorem Least.le {p : N M → Prop} (h : Least p i) (u : p j) : i ≤ j :=
  (total i j).resolve_right (fun lt => h.2 j lt u)

theorem seek_eq (h : Least (Hit d i a) j) : seek d i a = j :=
  pick_spec h (fun _ u => anti (Least.le u h.1) (h.le u.1))

theorem seek_spec (hd : Inside d) (h : Live d) (i a : N M) :
    Least (Hit d i a) (seek d i a) := by
  obtain ⟨j,hj⟩ := least_exists (p:=Hit d i a) (by
    rw [← hd.graph.fun_eq]; unfold Hit; fd) (h i a)
  rwa [seek_eq hj]

theorem numSeek {u : Γ → Fn M} {b c : Γ → N M}
    (hu : FnV A u) (hb : Num A b) (hc : Num A c) :
    Num A (fun t => seek (u t) (b t) (c t)) := by
  obtain ⟨_,_,rfl⟩ := hu.repr
  unfold seek
  apply Num.pick
  unfold Least Hit
  fd

theorem fnTimes {u : Γ → Fn M} (hu : FnV A u) : FnV A (fun t => times (u t)) := by
  unfold FnV times
  apply Num.iter (numSeek hu.up (Num.const _) (Num.const _)) (Num.norm (V.last _))
  exact numSeek hu.up.up.up (Num.norm (V.last _)).s (hu.up.up.up.call (Num.norm (V.last _)))

theorem insideTimes (hd : Inside d) : Inside (times d) :=
  (fnTimes (A:=base M) (FnV.fixed hd)).internal M.empty

theorem step_def (hd : Inside d) : Step (step d) :=
  fun _ h => numSeek (FnV.fixed hd) h.s ((FnV.fixed hd).call h)

theorem first_spec (hd : Inside d) (h : Live d) :
    Least (Hit d 0 (skip M)) (times d 0) := by
  rw [times,iter_zero _ (step_def hd)]
  exact seek_spec hd h _ _

theorem succ_spec (hd : Inside d) (h : Live d) (n : N M) :
    Least (Hit d (S (times d n)) (d (times d n))) (times d (S n)) := by
  unfold times
  rw [iter_succ _ (step_def hd)]
  exact seek_spec hd h _ _

theorem fnDisc {u v w : Γ → Real M} (hu : RV A u) (hv : RV A v) (hw : RV A w) :
    FnV A (fun t => disc (u t) (v t) (w t)) := by
  unfold FnV disc
  exact Num.cond (Num.eq hu.bit hv.bit)
    (Num.cond (Num.eq hu.bit hw.bit) (Num.const _) (Num.const _))
    (Num.cond (Num.eq hu.bit hw.bit) (Num.const _) (Num.const _))

theorem fnL {u v w : Γ → Real M} (hu : RV A u) (hv : RV A v) (hw : RV A w) :
    FnV A (fun t => L (u t) (v t) (w t)) := fnTimes (fnDisc hu hv hw)

theorem fnP {u v w : Γ → Real M} (hu : RV A u) (hv : RV A v) (hw : RV A w) :
    FnV A (fun t => P (u t) (v t) (w t)) :=
  (fnDisc hu hv hw).up.call (fnL hu hv hw)

theorem insideDisc (x y z : Real M) : Inside (disc x y z) :=
  (fnDisc (A:=base M) (.const x) (.const y) (.const z)).internal M.empty
theorem insideL (x y z : Real M) : Inside (L x y z) := insideTimes (insideDisc x y z)
theorem insideP (x y z : Real M) : Inside (P x y z) :=
  (fnP (A:=base M) (.const x) (.const y) (.const z)).internal M.empty

private theorem two_ne_one : S (1 : N M) ≠ 1 := (ne_of_lt (next _)).symm
private theorem skip_ne_one : skip M ≠ 1 := (ne_of_lt (trans (next _) (next _))).symm
private theorem skip_ne_two : skip M ≠ S 1 := (ne_of_lt (next _)).symm

theorem bit_cases (r : Real M) (i : N M) : bit r i = 0 ∨ bit r i = 1 := by
  unfold bit; split
  · exact .inr rfl
  · exact .inl rfl

/-- At a nonconstant column, the symbol names exactly the agreeing pair. -/
theorem disc_spec (x y z : Real M) (i : N M) :
    (disc x y z i = skip M ↔ bit x i = bit y i ∧ bit x i = bit z i) ∧
    (bit x i = bit y i ↔ disc x y z i = skip M ∨ disc x y z i = 0) ∧
    (bit x i = bit z i ↔ disc x y z i = skip M ∨ disc x y z i = 1) ∧
    (bit y i = bit z i ↔ disc x y z i = skip M ∨ disc x y z i = S 1) := by
  have t0 : skip M ≠ 0 := sn _
  rcases bit_cases x i with hx|hx <;>
    rcases bit_cases y i with hy|hy <;>
    rcases bit_cases z i with hz|hz <;>
    simp [disc,hx,hy,hz,nz,Ne.symm nz,t0,Ne.symm t0,sn,Ne.symm (sn _),two_ne_one,
      Ne.symm two_ne_one,skip_ne_one,Ne.symm skip_ne_one,skip_ne_two,Ne.symm skip_ne_two]

theorem trit (h : disc x y z i ≠ skip M) :
    disc x y z i = 0 ∨ disc x y z i = 1 ∨ disc x y z i = S 1 := by
  unfold disc
  split
  · split
    · exact (h ((disc_spec x y z i).1.mpr ⟨by assumption,by assumption⟩)).elim
    · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem live (h : Apart x y z) : Live (disc x y z) := by
  intro i a
  apply Classical.byContradiction
  intro fail
  have u (j) (hj : i ≤ j) : disc x y z j = skip M ∨ disc x y z j = a := by
    by_cases t : disc x y z j = skip M
    · exact .inl t
    · exact .inr (Classical.byContradiction fun f => fail ⟨j,hj,t,f⟩)
  by_cases h0 : a = 0
  · subst a
    exact h.1 ⟨i,fun j hj => (disc_spec x y z j).2.1.mpr (u j hj)⟩
  by_cases h1 : a = 1
  · subst a
    exact h.2.1 ⟨i,fun j hj => (disc_spec x y z j).2.2.1.mpr (u j hj)⟩
  apply h.2.2
  refine ⟨i,fun j hj => (disc_spec x y z j).2.2.2.mpr ?_⟩
  by_cases t : disc x y z j = skip M
  · exact .inl t
  have e := (u j hj).resolve_left t
  exact .inr (((trit t).resolve_left (fun k => h0 (e.symm.trans k))).resolve_left
    (fun k => h1 (e.symm.trans k)))

theorem active (hd : Inside d) (h : Live d) (n : N M) : d (times d n) ≠ skip M := by
  rcases casesN n with rfl|⟨i,rfl⟩
  · exact (first_spec hd h).1.2.1
  · exact (succ_spec hd h i).1.2.1

theorem grows (hd : Inside d) (h : Live d) (n : N M) : times d n < times d (S n) :=
  Sle.mp (succ_spec hd h n).1.1

theorem bound (hd : Inside d) (h : Live d) (n : N M) : n ≤ times d n := by
  apply D.ind (r:=fun i => i ≤ times d i) _ (zle _) _ n
  · rw [← (insideTimes hd).graph.fun_eq]; fd
  · exact fun i hi => Sle.mpr (llt hi (grows hd h i))

theorem rangeP (h : Apart x y z) (n : N M) :
    P x y z n = 0 ∨ P x y z n = 1 ∨ P x y z n = S 1 :=
  trit (active (insideDisc _ _ _) (live h) n)

theorem adjacent (h : Apart x y z) (n : N M) : P x y z n ≠ P x y z (S n) :=
  Ne.symm (succ_spec (insideDisc _ _ _) (live h) n).1.2.2

theorem Least.congr {p q : N M → Prop} (h : Least p i) (u : ∀ j, p j ↔ q j) :
    Least q i := ⟨(u _).mp h.1,fun j hj v => h.2 j hj ((u j).mpr v)⟩

/-- The first position after the largest common prefix. -/
theorem initial (h : Apart x y z) :
    Least (fun j => ¬ (bit x j = bit y j ∧ bit x j = bit z j)) (L x y z 0) := by
  apply (first_spec (insideDisc _ _ _) (live h)).congr
  intro j
  exact ⟨fun q t => q.2.1 ((disc_spec x y z j).1.mpr t),
    fun t => ⟨zle _,fun u => t ((disc_spec x y z j).1.mp u),
      fun u => t ((disc_spec x y z j).1.mp u)⟩⟩

def Same (x y z : Real M) (a j : N M) : Prop :=
  if a = 0 then bit x j = bit y j else if a = 1 then bit x j = bit z j
  else bit y j = bit z j

theorem same_iff (h : Apart x y z) (n j : N M) :
    Same x y z (P x y z n) j ↔ disc x y z j = skip M ∨ disc x y z j = P x y z n := by
  unfold Same
  rcases rangeP h n with t|t|t <;> rw [t]
  · rw [ite_eq_left rfl]; exact (disc_spec x y z j).2.1
  · rw [ite_eq_right nz,ite_eq_left rfl]; exact (disc_spec x y z j).2.2.1
  · rw [ite_eq_right (sn _),ite_eq_right two_ne_one]; exact (disc_spec x y z j).2.2.2

/-- After L n, take the first disagreement of the pair named by P n. -/
theorem next_disagreement (h : Apart x y z) (n : N M) :
    Least (fun j => L x y z n < j ∧ ¬ Same x y z (P x y z n) j) (L x y z (S n)) := by
  apply (succ_spec (insideDisc _ _ _) (live h) n).congr
  intro j
  rw [same_iff h n j]
  exact ⟨fun u => ⟨Sle.mp u.1,fun v => v.elim u.2.1 u.2.2⟩,
    fun u => ⟨Sle.mpr u.1,fun v => u.2 (.inl v),fun v => u.2 (.inr v)⟩⟩

/- A change of representatives can leave the two compressions at different
stages. At the first crossing of the common tail the earlier position either
coincides with the other one or belongs to the run just before it. -/
variable {T r s : N M}
def Agree (d e : Fn M) (T : N M) := ∀ j, T ≤ j → d j = e j
def Cross (d : Fn M) (T r : N M) := Least (fun n => T ≤ times d n) r

theorem crossing (hd : Inside d) (h : Live d) (T : N M) : ∃ r, Cross d T r :=
  least_exists (p:=fun n => T ≤ times d n)
    (by rw [← (insideTimes hd).graph.fun_eq]; fd) ⟨T,bound hd h T⟩

theorem transfer (g : Agree d e T) (hi : T ≤ i)
    (hj : Least (Hit d (S i) (d i)) j) : Least (Hit e (S i) (e i)) j := by
  apply hj.congr
  intro k
  unfold Hit
  exact and_congr_right fun u => by rw [g i hi,g k (ll hi (.inr (Sle.mp u)))]

theorem between (hd : Inside d) (h : Live d) (c : Cross d T r)
    (hi : T ≤ i) (lt : i < times d r) (act : d i ≠ skip M) :
    Least (Hit d (S i) (d i)) (times d r) := by
  rcases casesN r with rfl|⟨n,rfl⟩
  · exact ((first_spec hd h).2 i lt ⟨zle _,act,act⟩).elim
  have low : S (times d n) ≤ i :=
    Sle.mpr ((total i (times d n)).resolve_left fun t => c.2 n (next n) (ll hi t))
  have w := succ_spec hd h n
  have eq : d i = d (times d n) := by
    exact Classical.byContradiction fun u => w.2 i lt ⟨low,act,u⟩
  rw [eq]
  exact ⟨⟨Sle.mpr lt,w.1.2⟩,fun k hk u => w.2 k hk
    ⟨ll low (.inr (Sle.mp u.1)),u.2⟩⟩

theorem catch_up (hd : Inside d) (he : Inside e) (h : Live d) (v : Live e)
    (g : Agree d e T) (cr : Cross d T r) (cs : Cross e T s)
    (lt : times d r < times e s) : times d (S r) = times e s := by
  have act : e (times d r) ≠ skip M := by rw [← g _ cr.1]; exact active hd h r
  have t := between he v cs cr.1 lt act
  exact (seek_eq (succ_spec hd h r)).symm.trans
    (seek_eq (transfer (d:=e) (e:=d) (fun i k => (g i k).symm) cr.1 t))

theorem meet (hd : Inside d) (he : Inside e) (h : Live d) (v : Live e)
    (g : Agree d e T) : ∃ r s, times d r = times e s ∧ T ≤ times d r := by
  obtain ⟨r,cr⟩ := crossing hd h T
  obtain ⟨s,cs⟩ := crossing he v T
  rcases total (times d r) (times e s) with (eq|lt)|lt
  · exact ⟨r,s,eq,cr.1⟩
  · exact ⟨S r,s,catch_up hd he h v g cr cs lt,ll cr.1 (.inr (grows hd h r))⟩
  · exact ⟨r,S s,(catch_up he hd v h (fun i k => (g i k).symm) cs cr lt).symm,cr.1⟩

theorem sync (hd : Inside d) (he : Inside e) (h : Live d) (v : Live e)
    (g : Agree d e T) : Tail (fun i => d (times d i)) (fun j => e (times e j)) := by
  obtain ⟨r,s,eq,hr⟩ := meet hd he h v g
  refine ⟨r,s,fun n => ?_⟩
  have u : times d (plus r n) = times e (plus s n) ∧ T ≤ times d (plus r n) := by
    apply D.ind (r:=fun n => times d (plus r n) = times e (plus s n) ∧
      T ≤ times d (plus r n)) _ _ _ n
    · rw [← (insideTimes hd).graph.fun_eq,← (insideTimes he).graph.fun_eq]; fd
    · rw [p0,p0]; exact ⟨eq,hr⟩
    rintro m ⟨w,c⟩
    rw [ps,ps]
    have t := transfer g c (succ_spec hd h (plus r m))
    rw [w] at t
    exact ⟨(seek_eq t).symm.trans (seek_eq (succ_spec he v _)),ll c (.inr (grows hd h _))⟩
  exact (g _ u.2).trans (congrArg e u.1)

theorem tail (h : Apart x y z) (hx : E0 x x') (hy : E0 y y') (hz : E0 z z') :
    Tail (P x y z) (P x' y' z') := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw⟩ := hz
  let T := plus (plus u v) w
  have g : Agree (disc x y z) (disc x' y' z') T := by
    intro j hj
    have q := ll (leP (plus u v) w) hj
    unfold disc
    rw [hu j (ll (leP _ _) q),hv j (ll (leQ _ _) q),hw j (ll (leQ _ _) hj)]
  have v' : Live (disc x' y' z') := by
    intro i a
    obtain ⟨j,hj⟩ := live h (plus T i) a
    refine ⟨j,ll (leQ _ _) hj.1,?_⟩
    rw [← g _ (ll (leP _ _) hj.1)]
    exact hj.2
  exact sync (insideDisc _ _ _) (insideDisc _ _ _) (live h) v' g

end IU823FO.TraceP
