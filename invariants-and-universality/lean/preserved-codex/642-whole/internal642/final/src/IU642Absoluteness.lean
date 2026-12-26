import IU642Internal

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {I : Model.{u}} {M : Model.{v}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

/-- A membership inclusion into an arbitrary ambient membership model.
Downward closure is relative to its membership relation. Neither model
is required to be externally well founded or omega-standard. -/
structure Layer (I : Model.{u}) (M : Model.{v}) where
  obj : I.obj → M.obj
  mem : ∀ a b, M.mem (obj a) (obj b) ↔ I.mem a b
  down : ∀ a b, M.mem b (obj a) → ∃ c, b = obj c

namespace Layer
variable (e : Layer I M)

theorem inj {a b : I.obj} (h : e.obj a = e.obj b) : a = b := by
  apply I.ext
  intro t
  rw [← e.mem,← e.mem,h]

theorem empty : e.obj I.empty = M.empty := by
  apply M.ext
  intro t
  refine iff_of_false (fun h => ?_) (M.empty_spec _)
  obtain ⟨c,rfl⟩ := e.down _ _ h
  exact I.empty_spec _ ((e.mem _ _).mp h)

theorem pair (a b : I.obj) : e.obj (I.pair a b) = M.pair (e.obj a) (e.obj b) := by
  apply M.ext
  intro t
  rw [M.pair_spec]
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := e.down _ _ h
    exact ((I.pair_spec _ _ c).mp ((e.mem _ _).mp h)).imp (congrArg _) (congrArg _)
  · rintro (rfl|rfl) <;> rw [e.mem,I.pair_spec] <;> simp

theorem op (a b : I.obj) :
    e.obj (I.ordered a b) = M.ordered (e.obj a) (e.obj b) := by
  simp only [Sets.ordered,Sets.singleton,e.pair]

theorem nSucc (a : I.obj) : e.obj (I.succ a) = M.succ (e.obj a) := by
  apply M.ext
  intro t
  unfold Sets.succ Sets.singleton
  rw [M.union_spec]
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := e.down _ _ h
    obtain ⟨b,k,v⟩ := (I.union_spec _ _).mp ((e.mem _ _).mp h)
    refine ⟨e.obj b,?_,(e.mem _ _).mpr v⟩
    rw [← e.pair,← e.pair,e.mem]; exact k
  · rintro ⟨b,k,v⟩
    rw [← e.pair,← e.pair] at k
    obtain ⟨y,rfl⟩ := e.down _ _ k
    obtain ⟨x,rfl⟩ := e.down _ _ v
    rw [e.mem,I.union_spec]
    exact ⟨y,(e.mem _ _).mp k,(e.mem _ _).mp v⟩

/-- Downward closure and ZF force equality of the two omegas, even
when either has nonstandard elements from the metatheory's perspective. -/
theorem omega : e.obj I.omega = M.omega := by
  have up : M.sub M.omega (e.obj I.omega) := by
    apply M.infinity.2
    constructor
    · rw [← e.empty,e.mem]; exact I.infinity.1.1
    · intro x h
      obtain ⟨i,rfl⟩ := e.down _ _ h
      rw [← e.nSucc,e.mem]
      exact I.infinity.1.2 i ((e.mem _ _).mp h)
  obtain ⟨T,H⟩ := sep (e.obj I.omega) (p:=fun z => ¬ M.mem z M.omega)
    ((V.root M).mem (V.const _)).neg
  apply M.ext
  intro x
  refine ⟨fun h => ?_,up x⟩
  apply Classical.byContradiction; intro u
  have ht := (H x).mpr ⟨h,u⟩
  obtain ⟨y,hy,least⟩ := M.foundation T (fun d => M.empty_spec _ (d ▸ ht))
  obtain ⟨b,no⟩ := (H y).mp hy
  obtain ⟨z,rfl⟩ := e.down _ _ b
  let j : N I := ⟨z,(e.mem _ _).mp b⟩
  change ¬ M.mem (e.obj j.v) M.omega at no
  change ∀ t, M.mem t (e.obj j.v) → ¬ M.mem t T at least
  rcases casesN j with q|⟨k,q⟩
  · rw [q] at no
    exact no (e.empty.symm ▸ M.infinity.1.1)
  rw [q] at no least
  have predOK : M.mem (e.obj k.v) M.omega := by
    apply Classical.byContradiction
    intro bad
    exact least _ ((e.mem _ _).mpr (next k)) ((H _).mpr ⟨(e.mem _ _).mpr k.ok,bad⟩)
  apply no
  change M.mem (e.obj (I.succ k.v)) M.omega
  rw [e.nSucc]
  exact M.infinity.1.2 _ predOK

def nn (i : N I) : N M := ⟨e.obj i.v,e.omega ▸ (e.mem _ _).mpr i.ok⟩
theorem onto (i : N M) : ∃ j, i = e.nn j := by
  have h : M.mem i.v (e.obj I.omega) := by rw [e.omega]; exact i.ok
  obtain ⟨c,hc⟩ := e.down _ _ h
  rw [hc] at h
  exact ⟨⟨c,(e.mem _ _).mp h⟩,N.ext hc⟩
theorem eq (a b : N I) : e.nn a = e.nn b ↔ a = b :=
  ⟨fun h => N.ext (e.inj (congrArg N.v h)),congrArg _⟩
theorem lt (a b : N I) : e.nn a < e.nn b ↔ a < b := e.mem _ _
theorem le (a b : N I) : e.nn a ≤ e.nn b ↔ a ≤ b := or_congr (e.eq _ _) (e.lt _ _)
theorem zero : e.nn 0 = 0 := N.ext e.empty
theorem succ (i : N I) : e.nn (S i) = S (e.nn i) := N.ext (e.nSucc _)
theorem one : e.nn 1 = 1 := (e.succ 0).trans (congrArg S e.zero)

theorem rd (f x : I.obj) : read M (e.obj f) (e.obj x) = e.obj (read I f x) := by
  have iff (y) : M.atPair (e.obj f) (e.obj x) (e.obj y) ↔ I.atPair f x y := by
    rw [Sets.atPair,← e.op,e.mem]; rfl
  have back (y) (h : M.atPair (e.obj f) (e.obj x) y) : ∃ z, y = e.obj z := by
    have q : M.mem (M.pair (e.obj x) y) (M.ordered (e.obj x) y) :=
      (M.pair_spec _ _ _).mpr (.inr rfl)
    have t := (M.pair_spec (e.obj x) y y).mpr (.inr rfl)
    obtain ⟨c,hc⟩ := e.down _ _ h
    rw [hc] at q
    obtain ⟨b,hb⟩ := e.down _ _ q
    rw [hb] at t
    exact e.down _ _ t
  apply ((pick_iff _ _ _).mpr ?_).symm
  rcases (pick_iff I.empty (I.atPair f x) (read I f x)).mp rfl with ⟨u,k⟩|⟨u,k⟩
  · refine .inl ⟨(iff _).mpr u,?_⟩
    intro z hz
    obtain ⟨v,rfl⟩ := back z hz
    exact congrArg _ (k _ ((iff _).mp hz))
  · refine .inr ⟨(congrArg _ u).trans e.empty,?_⟩
    rintro ⟨y,h,g⟩
    obtain ⟨z,rfl⟩ := back _ h
    exact k ⟨z,(iff _).mp h,fun b v => e.inj (g _ ((iff _).mpr v))⟩

theorem asNat (x : I.obj) : e.nn (asN I x) = asN M (e.obj x) := by
  have m : M.mem (e.obj x) M.omega ↔ I.mem x I.omega := e.omega ▸ e.mem x I.omega
  unfold asN
  by_cases h : I.mem x I.omega
  · rw [dite_eq_left h,dite_eq_left (m.mpr h)]; rfl
  · rw [dite_eq_right h,dite_eq_right (mt m.mp h),e.zero]
theorem valueAt (f : I.obj) (i : N I) :
    e.nn (val I f i) = val M (e.obj f) (e.nn i) := by
  change e.nn (asN I (read I f i.v)) = asN M (read M (e.obj f) (e.obj i.v))
  rw [e.rd,e.asNat]

theorem rec_eq {f : N I → N I → N I} {g : N M → N M → N M}
    (d : Step f) (h : ∀ i j, e.nn (f i j) = g (e.nn i) (e.nn j)) (b n : N I) :
    e.nn (iter b f n) = iter (e.nn b) g (e.nn n) := by
  obtain ⟨F,t⟩ := trace_exists b d n
  have k : Trace (e.nn b) g (e.nn n) (e.obj F) := by
    constructor
    · rw [← e.zero,← e.valueAt,t.1]
    · intro i hi
      obtain ⟨j,rfl⟩ := e.onto i
      rw [← e.succ,← e.valueAt,← e.valueAt,t.2 _ ((e.lt _ _).mp hi),h]
  rw [t.unique,k.unique,e.valueAt]

end Layer
end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {I : Model.{u}} {M : Model.{v}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

namespace Layer
variable (e : Layer I M)

theorem add (a b : N I) : e.nn (plus a b) = plus (e.nn a) (e.nn b) :=
  e.rec_eq stS (fun _ j => e.succ j) _ _

theorem tri_eq (a : N I) : e.nn (tri a) = tri (e.nn a) := by
  have t := e.rec_eq (f:=fun i z => plus z (S i)) (g:=fun i z => plus z (S i)) stT (by
    intro i z; rw [e.add,e.succ]) 0 a
  rwa [e.zero] at t

theorem pr (a b : N I) : e.nn (cp a b) = cp (e.nn a) (e.nn b) := by
  unfold cp; rw [e.add,e.tri_eq,e.add]

theorem unpair (n : N I) : ∃ a b, cp a b = n := by
  apply D.ind (r:=fun i => ∃ a b, cp a b = i) _ ⟨0,0,by simp [cp]⟩ _ n
  · fd
  rintro i ⟨a,b,rfl⟩
  rcases casesN a with rfl|⟨k,rfl⟩
  · refine ⟨S b,0,?_⟩
    simp [cp,ts]
  · refine ⟨k,S b,?_⟩
    rw [cp,cp,ps k b,sp,ps]

theorem low (a : N I) : e.nn (lo a) = lo (e.nn a) := by
  obtain ⟨b,c,rfl⟩ := unpair a
  rw [lo_cp,e.pr,lo_cp]
theorem high (a : N I) : e.nn (hi a) = hi (e.nn a) := by
  obtain ⟨b,c,rfl⟩ := unpair a
  rw [hi_cp,e.pr,hi_cp]

theorem prev (a : N I) : e.nn (pred a) = pred (e.nn a) := by
  rcases casesN a with rfl|⟨i,rfl⟩
  · rw [pred0,e.zero,pred0]
  · rw [pred_s,e.succ,pred_s]
theorem cut_eq (a b : N I) : e.nn (cut a b) = cut (e.nn a) (e.nn b) :=
  e.rec_eq psStep (fun _ j => e.prev j) _ _
theorem pop_eq (a b : N I) : e.nn (pop a b) = pop (e.nn a) (e.nn b) :=
  e.rec_eq (f:=fun _ i => hi i) (fun _ v => v.hi) (fun _ j => e.high j) _ _
theorem look_eq (a b : N I) : e.nn (look a b) = look (e.nn a) (e.nn b) := by
  unfold look
  rw [e.low,e.pop_eq,e.high,e.cut_eq,e.prev,e.low]
theorem even (a : N I) : e.nn (ev a) = ev (e.nn a) := e.add _ _

theorem times (a b : N I) : e.nn (mul a b) = mul (e.nn a) (e.nn b) := by
  have t := e.rec_eq (f:=fun _ i => plus i a) (g:=fun _ i => plus i (e.nn a))
    (fun _ u => u.add (Num.const _)) (fun _ i => e.add _ _) 0 b
  rwa [e.zero] at t
theorem fact (a : N I) : e.nn (fac a) = fac (e.nn a) := by
  have t := e.rec_eq (f:=fun i j => mul j (S i)) (g:=fun i j => mul j (S i))
    (fun i j => dmul j i.s) (by intro i j; rw [e.times,e.succ]) 1 a
  rwa [e.one] at t
theorem dyad (a : N I) : e.nn (pow2 a) = pow2 (e.nn a) := by
  have t := e.rec_eq (f:=fun _ j => plus j j) (g:=fun _ j => plus j j)
    (fun _ j => j.add j) (fun _ j => e.add j j) 1 a
  rwa [e.one] at t

def real (a : Real I) : Real M := by
  refine ⟨e.obj a.v,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := e.down _ _ hx
  rw [← e.omega,e.mem]
  exact a.sub _ ((e.mem _ _).mp hx)

theorem digit (a : Real I) (i : N I) : e.nn (bit a i) = bit (e.real a) (e.nn i) := by
  change e.nn (if I.mem i.v a.v then 1 else 0) =
    if M.mem (e.obj i.v) (e.obj a.v) then 1 else 0
  by_cases h : I.mem i.v a.v
  · rw [ite_eq_left h,ite_eq_left ((e.mem _ _).mpr h),e.one]
  · rw [ite_eq_right h,ite_eq_right (mt (e.mem _ _).mp h),e.zero]

theorem bool_eq (i : N I) : e.nn (bool i) = bool (e.nn i) := by
  have t : e.nn i = 0 ↔ i = 0 := by rw [← e.zero,e.eq]
  unfold bool
  by_cases h : i = 0
  · rw [ite_eq_left h,ite_eq_left (t.mpr h),e.zero]
  · rw [ite_eq_right h,ite_eq_right (mt t.mp h),e.one]

theorem cost (a b : Real I) (i : N I) :
    e.nn (delta a b i) = delta (e.real a) (e.real b) (e.nn i) := by
  unfold delta
  rw [← e.digit,← e.digit]
  by_cases h : bit a i = bit b i
  · rw [ite_eq_left h,ite_eq_left ((e.eq _ _).mpr h),e.zero]
  · rw [ite_eq_right h,ite_eq_right (mt (e.eq _ _).mp h),e.fact]

theorem numerator (a b : Real I) (i : N I) :
    e.nn (num a b i) = num (e.real a) (e.real b) (e.nn i) := by
  have t := e.rec_eq (f:=fun n z => plus (mul z (S n)) (delta a b n)) (g:=fun n z => plus (mul z (S n)) (delta (e.real a) (e.real b) n))
    (nStep a b) (by intro n z; rw [e.add,e.times,e.succ,e.cost]) 0 i
  rwa [e.zero] at t

theorem band_eq (a b : Real I) (l i : N I) :
    e.nn (band a b l i) = band (e.real a) (e.real b) (e.nn l) (e.nn i) := by
  have t := e.rec_eq (f:=fun n z => plus (mul z (S n)) (if n < l then 0 else delta a b n)) (g:=fun n z => plus (mul z (S n))
      (if n < e.nn l then 0 else delta (e.real a) (e.real b) n)) (bandStep a b l)
    (by
      intro n z
      rw [e.add,e.times,e.succ]
      by_cases h : n < l
      · rw [ite_eq_left h,ite_eq_left ((e.lt _ _).mpr h),e.zero]
      · rw [ite_eq_right h,ite_eq_right (mt (e.lt _ _).mp h),e.cost]) 0 i
  rwa [e.zero] at t

theorem harm (a b : Real I) : Harm (e.real a) (e.real b) ↔ Harm a b := by
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨k,rfl⟩ := e.onto K
    refine ⟨k,fun n => ?_⟩
    have u := h (e.nn n)
    rwa [← e.numerator,← e.fact,← e.times,e.le] at u
  · rintro ⟨k,h⟩
    refine ⟨e.nn k,fun n => ?_⟩
    obtain ⟨j,rfl⟩ := e.onto n
    rw [← e.numerator,← e.fact,← e.times,e.le]
    exact h _

end Layer
end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {I : Model.{u}} {M : Model.{v}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

namespace Layer
variable (e : Layer I M)

theorem allN {p : N M → Prop} {q : N I → Prop} (h : ∀ i, p (e.nn i) ↔ q i) :
    (∀ i, p i) ↔ ∀ i, q i := by
  refine ⟨fun k i => (h i).mp (k _),fun k j => ?_⟩
  obtain ⟨i,rfl⟩ := e.onto j
  exact (h i).mpr (k i)

theorem exN {p : N M → Prop} {q : N I → Prop} (h : ∀ i, p (e.nn i) ↔ q i) :
    (∃ i, p i) ↔ ∃ i, q i := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := e.onto j
    exact ⟨i,(h i).mp hj⟩
  · rintro ⟨i,v⟩; exact ⟨_,(h i).mpr v⟩

theorem pre (a b : N I) : Pre (e.nn a) (e.nn b) ↔ Pre a b := by
  unfold Pre; rw [← e.low,← e.low,e.le]
  apply and_congr Iff.rfl
  apply e.allN; intro i; rw [e.lt,← e.look_eq,← e.look_eq,e.eq]

theorem fit (a : Real I) (w : N I) : Fits (e.real a) (e.nn w) ↔ Fits a w := by
  unfold Fits
  apply e.allN
  intro i
  rw [← e.low,e.lt,← e.digit,← e.look_eq,← e.bool_eq,e.eq]

theorem pad (w : N I) : padded (e.nn w) = e.real (padded w) := by
  have h (i : N I) : bit (padded w) i = bool (if i < lo w then look w i else 0) :=
    Inside.bit_tape (a:=fun j => if j < lo w then look w j else 0) (graph_exists (by fpure)) i
  have t (i : N M) : bit (padded (e.nn w)) i =
      bool (if i < lo (e.nn w) then look (e.nn w) i else 0) :=
    Inside.bit_tape (a:=fun j => if j < lo (e.nn w) then look (e.nn w) j else 0)
      (graph_exists (by fpure)) i
  apply Real.by_bit
  intro j
  obtain ⟨i,rfl⟩ := e.onto j
  rw [t,← e.digit,h,e.bool_eq,← e.low,← e.look_eq]
  by_cases l : i < lo w
  · rw [ite_eq_left l,ite_eq_left ((e.lt _ _).mpr l)]
  · rw [ite_eq_right l,ite_eq_right (mt (e.lt _ _).mp l),e.zero]

theorem mem_bit (z : Real I) (i : N I) :
    M.mem (e.nn i).v (e.real z).v ↔ I.mem i.v z.v := e.mem _ _

theorem depth (r a : Real I) (n l : N I) :
    AtDepth (e.real r) (e.nn n) (e.nn l) (e.real a) ↔ AtDepth r n l a := by
  unfold AtDepth
  apply e.exN
  intro i
  have h : cp (0 : N M) (cp (e.nn n) (e.nn i)) = e.nn (cp 0 (cp n i)) := by
    rw [e.pr,e.pr,e.zero]
  rw [← e.low,e.le,e.fit,h,e.mem_bit]

theorem read_test (r a b : Real I) (n l : N I) :
    ReadAt (e.real r) (e.nn n) (e.nn l) (e.real a) (e.real b) ↔ ReadAt r n l a b := by
  unfold ReadAt
  apply and_congr (e.depth _ _ _ _)
  apply e.exN
  intro i
  have h : cp (1 : N M) (cp (e.nn n) (cp (bit (e.real b) (e.nn n)) (e.nn i))) =
      e.nn (cp 1 (cp n (cp (bit b n) i))) := by rw [e.pr,e.pr,e.pr,e.one,e.digit]
  rw [← e.low,e.le,e.fit,h,e.mem_bit]

theorem lft (a : Real I) : left (e.real a) = e.real (left a) := by
  apply Real.by_bit
  intro i
  obtain ⟨j,rfl⟩ := e.onto i
  rw [← e.digit,left_bit,left_bit,e.digit,e.even]

theorem rgt (a : Real I) : right (e.real a) = e.real (right a) := by
  apply Real.by_bit
  intro i
  obtain ⟨j,rfl⟩ := e.onto i
  rw [← e.digit,right_bit,right_bit,e.digit,e.succ,e.even]

theorem limit_eq (a b : Real I) (k n : N I) :
    num (e.real a) (e.real b) (e.nn n) ≤ mul (e.nn k) (fac (e.nn n)) ↔
      num a b n ≤ mul k (fac n) := by
  rw [← e.numerator,← e.fact,← e.times,e.le]

theorem bounded (a b : Real I) (n l : N I) :
    (∃ k, k ≤ e.nn l ∧ ¬ num (e.real a) (e.real b) k ≤ mul (e.nn n) (fac k)) ↔
    ∃ k, k ≤ l ∧ ¬ num a b k ≤ mul n (fac k) := by
  apply e.exN
  intro j; rw [e.le,e.limit_eq]

theorem failure (r z : Real I) (rev : Bool) (K n l : N I) :
    Failure (e.real r) rev (e.nn K) (e.nn n) (e.nn l) (e.real z) ↔
    Failure r rev K n l z := by
  simp only [Failure,Check,e.lft,e.rgt,e.lt,e.read_test]
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,e.limit_eq,e.bounded]

theorem cert (r : Real I) (rev : Bool) (K n w : N I) :
    Cert (Failure (e.real r) rev (e.nn K)) (e.nn n) (e.nn w) ↔
      Cert (Failure r rev K) n w := by
  unfold Cert
  apply e.exN
  intro l
  rw [← e.even,← e.even,← e.low,e.le,e.pad,e.failure]

theorem guard (r : Real I) (rev : Bool) (K n w : N I) :
    Guard (Failure (e.real r) rev (e.nn K)) (e.nn n) (e.nn w) ↔
      Guard (Failure r rev K) n w := by
  unfold Guard
  apply e.allN; intro i
  rw [e.le,e.cert]

theorem rank_up {r : Real I} {rev : Bool} {K : N I} {R : I.obj}
    (h : Ranked (Failure r rev K) R) :
    Ranked (Failure (e.real r) rev (e.nn K)) (e.obj R) := by
  intro n w v a b c
  obtain ⟨i,rfl⟩ := e.onto n
  obtain ⟨x,rfl⟩ := e.onto w
  obtain ⟨y,rfl⟩ := e.onto v
  rw [← e.succ,e.guard] at a
  rw [← e.low,← e.low,e.lt] at c
  rw [← e.succ,← e.pr,← e.pr]
  change M.mem (read M (e.obj R) (e.obj (cp (S i) y).v))
    (read M (e.obj R) (e.obj (cp i x).v))
  rw [e.rd,e.rd,e.mem]
  exact h _ _ _ a ((e.pre _ _).mp b) c

/-- Truth of the coded reduction transfers even to new ambient
reals. No enumerability or external well-foundedness is required. -/
theorem sound_up {r : Real I} (h : Sound r) : Sound (e.real r) := by
  apply sound_of_rankings
  intro rev K
  obtain ⟨k,rfl⟩ := e.onto K
  obtain ⟨R,d⟩ := (ranking_test _).mp h rev k
  exact ⟨_,e.rank_up d⟩

end Layer
end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {I : Model.{u}} {M : Model.{v}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

namespace Layer
variable (e : Layer I M)

theorem test_at (r a : Real I) (j : N I) :
    TestAt (e.real r) (e.nn j) (e.real a) ↔ TestAt r j a := by
  unfold TestAt
  apply e.exN
  intro w
  rw [← e.zero,← e.pr,← e.pr,e.mem_bit,e.fit]

theorem output_at (r a : Real I) (i b : N I) :
    OutputAt (e.real r) (e.real a) (e.nn i) (e.nn b) ↔ OutputAt r a i b := by
  unfold OutputAt
  apply e.exN
  intro w
  rw [← e.one,← e.pr,← e.pr,← e.pr,e.mem_bit,e.fit]

theorem open_set (r a : Real I) : Gdelta (e.real r) (e.real a) ↔ Gdelta r a :=
  e.allN (e.test_at r a)

theorem decodes (r a b : Real I) :
    Decodes (e.real r) (e.real a) (e.real b) ↔ Decodes r a b := by
  unfold Decodes
  apply e.allN; intro i; rw [← e.digit,e.output_at]

theorem read_prefix (r a b : Real I) (n : N I) :
    ReadsPrefix (e.real r) (e.real a) (e.real b) (e.nn n) ↔ ReadsPrefix r a b n := by
  unfold ReadsPrefix
  apply e.allN; intro i; rw [e.lt,← e.digit,e.output_at]

theorem sound_iff (r : Real I) : Sound (e.real r) ↔ Sound r := by
  refine ⟨?_,e.sound_up⟩
  intro h a b c d p q u v
  rw [← e.harm,← e.harm c d]
  exact h _ _ _ _ ((e.open_set _ _).mpr p) ((e.decodes _ _ _).mpr q)
    ((e.open_set _ _).mpr u) ((e.decodes _ _ _).mpr v)

def fn (t : Fn I) := val M (e.obj (graphOf t))
theorem internal (t : Fn I) : Inside (e.fn t) := fnVal _ _
theorem call {t : Fn I} (h : Inside t) (n : N I) : e.fn t (e.nn n) = e.nn (t n) := by
  rw [fn,← e.valueAt,h.graph.fun_eq]

theorem init (a : Real I) (n : N I) :
    initial (e.real a) (e.nn n) = e.nn (initial a n) := by
  unfold initial tab stack
  have d : Step (fun i z => cp (bit a i) z) :=
    fun k l => ((FnV.fixed (bitIn a)).call k).cp l
  have h := e.rec_eq (f:=fun i z => cp (bit a i) z) (g:=fun i z => cp (bit (e.real a) i) z)
    d (by intro i z; rw [e.pr,e.digit]) 0 n
  rw [e.zero] at h
  rw [e.pr,h]

theorem table {t : Fn I} (h : Inside t) (a : Real I) :
    tableMap (e.fn t) (e.real a) = e.real (tableMap t a) := by
  apply Real.by_bit
  intro n
  obtain ⟨i,rfl⟩ := e.onto n
  rw [table_bit (e.internal _),← e.digit,table_bit h,← e.succ,e.init,e.call h,
    e.bool_eq,e.look_eq]

theorem tree_up {m t : Fn I} (h : Tree m t) : Tree (e.fn m) (e.fn t) := by
  refine ⟨e.internal _,e.internal _,?_,?_,?_⟩
  · rw [← e.zero,e.call h.1,h.2.2.1]
  · intro n
    obtain ⟨i,rfl⟩ := e.onto n
    rw [← e.succ,e.call h.1,e.call h.1,e.lt]
    exact h.2.2.2.1 i
  intro a n
  obtain ⟨i,rfl⟩ := e.onto n
  let l := plus (e.nn i) (e.nn (m i))
  obtain ⟨w,hw⟩ := e.onto (initial a l)
  let b := padded w
  have same : Agree a (e.real b) l := by
    have z := sample a l
    rwa [hw,e.pad] at z
  have ins := initial_eq (same.short (leP _ _))
  rw [ins,e.init,e.call h.2.1,← e.low,e.call h.1]
  obtain ⟨z,f⟩ := h.2.2.2.2 b i
  refine ⟨congrArg _ z,?_⟩
  have p := (e.fit _ _).mpr f
  rw [← e.table h.2.1] at p
  intro j hj
  rw [← e.low,z] at hj
  have u := initial_eq (same.short (Sle.mpr (tll hj (leQ _ _))))
  have eq : bit (tableMap (e.fn t) a) j = bit (tableMap (e.fn t) (e.real b)) j := by
    rw [table_bit (e.internal _),table_bit (e.internal _),u]
  rw [eq]
  exact p _ (by rw [← e.low,z]; exact hj)

theorem accurate {m : Fn I} (d : Inside m) (n : N I) (a b x y : Real I) :
    Accuracy (e.fn m) (e.nn n) (e.real a) (e.real b) (e.real x) (e.real y) ↔
      Accuracy m n a b x y := by
  have h : (if bit (e.real a) (e.nn n) = bit (e.real b) (e.nn n) then 0
      else mul (fac (e.nn (m (S n)))) (pow2 (e.nn (S (S n))))) =
      e.nn (if bit a n = bit b n then 0 else mul (fac (m (S n))) (pow2 (S (S n)))) := by
    rw [← e.digit,← e.digit]
    by_cases q : bit a n = bit b n
    · rw [ite_eq_left ((e.eq _ _).mpr q),ite_eq_left q,e.zero]
    · rw [ite_eq_right (mt (e.eq _ _).mp q),ite_eq_right q,e.times,e.fact,e.dyad]
  simp only [Accuracy,← e.succ,e.call d]
  rw [h]
  simp only [← e.band_eq,← e.fact,← e.dyad,
    ← e.times,← e.add,e.lt]

end Layer
end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {I : Model.{u}} {M : Model.{v}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def TotalCode (t : Fn M) (r : Real M) :=
  (∀ j w, M.mem (cp 0 (cp j w)).v r.v ↔ w = 0) ∧
  ∀ i b w, M.mem (cp 1 (cp i (cp b w))).v r.v ↔
    i < lo w ∧ bit (tableMap t (padded w)) i = b

theorem total_code {t : Fn M} (h : Inside t) : ∃ r, TotalCode t r := by
  let P (n : N M) := (lo n = 0 ∧ hi (hi n) = 0) ∨
    (lo n = 1 ∧ lo (hi n) < lo (hi (hi (hi n))) ∧
      bit (tableMap t (padded (hi (hi (hi n))))) (lo (hi n)) = lo (hi (hi n)))
  have d : D (base M) (fun x => P (asN M x)) := by
    have u := Num.norm (V.root M)
    unfold P
    apply D.or; · fd
    apply D.and; · fd
    apply D.and; · fd
    exact (((table_local h (dpadded u.hi.hi.hi)).bit.call u.hi.lo).eq u.hi.hi.lo)
  obtain ⟨T,q,sub⟩ := sepN (Q:=P) d
  refine ⟨⟨T,sub⟩,?_,?_⟩
  · intro j w
    change M.mem (cp 0 (cp j w)).v T ↔ _
    rw [q]; simp [P,Ne.symm nz]
  · intro i b w
    change M.mem (cp 1 (cp i (cp b w))).v T ↔ _
    rw [q]; simp [P,nz]

theorem total_decodes {t : Fn M} {r : Real M} (h : Inside t) (c : TotalCode t r)
    (a b : Real M) : Decodes r a b ↔ tableMap t a = b := by
  have get (i w) (hw : i < lo w) (e : Fits a w) :
      bit (tableMap t a) i = bit (tableMap t (padded w)) i := by
    have d := initial_eq ((e.compare (paddedFits w)).short (Sle.mpr hw))
    rw [table_bit h,table_bit h,d]
  constructor
  · intro dec
    apply Real.by_bit
    intro i
    obtain ⟨w,u,v⟩ := dec i
    obtain ⟨l,k⟩ := (c.2 _ _ _).mp u
    exact (get _ _ l v).trans k
  · rintro rfl i
    refine ⟨initial a (S i),(c.2 _ _ _).mpr ?_,initialFits a _⟩
    have e : i < lo (initial a (S i)) := by rw [initial,lo_tab]; exact next _
    exact ⟨e,(get i _ e (initialFits a _)).symm⟩

def Reduces (t : Fn M) :=
  ∀ a b, Harm a b ↔ Harm (tableMap t a) (tableMap t b)

theorem total_sound {t : Fn M} {r : Real M} (h : Inside t) (c : TotalCode t r) :
    Sound r ↔ Reduces t := by
  have all (a : Real M) : Gdelta r a := fun j =>
    ⟨0,(c.1 j 0).mpr rfl,fun i u => (lt0 i (lo_zero ▸ u)).elim⟩
  constructor
  · intro good a b
    exact good _ _ _ _ (all a) ((total_decodes h c _ _).mpr rfl)
      (all b) ((total_decodes h c _ _).mpr rfl)
  · intro u a b x y _ hx _ hy
    rw [← (total_decodes h c _ _).mp hx,← (total_decodes h c _ _).mp hy]
    exact u _ _

namespace Layer
variable (e : Layer I M)

theorem code_up {t : Fn I} {r : Real I} (h : Inside t) (c : TotalCode t r) :
    TotalCode (e.fn t) (e.real r) := by
  constructor
  · intro j w
    obtain ⟨i,rfl⟩ := e.onto j
    obtain ⟨v,rfl⟩ := e.onto w
    rw [← e.zero,← e.pr,← e.pr,e.mem_bit,c.1,e.eq]
  · intro i b w
    obtain ⟨j,rfl⟩ := e.onto i
    obtain ⟨a,rfl⟩ := e.onto b
    obtain ⟨v,rfl⟩ := e.onto w
    rw [← e.one,← e.pr,← e.pr,← e.pr,e.mem_bit,c.2,← e.low,e.lt,e.pad,e.table h,
      ← e.digit,e.eq]

theorem reduction {t : Fn I} (h : Inside t) :
    Reduces (e.fn t) ↔ Reduces t := by
  obtain ⟨r,c⟩ := total_code h
  rw [← total_sound h c,← total_sound (e.internal _) (e.code_up h c),e.sound_iff]

end Layer
end IU823FO.CM642
end

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {I : Model.{u}} {M : Model.{v}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

namespace Layer
variable (e : Layer I M)

theorem meets {r : Real I} {p : Fn I} (dp : Inside p)
    (h : ∀ x, Gdelta r (tableMap p x)) :
    ∀ j, ∃ l, ∀ w, AtDepth (e.real r) j l (tableMap (e.fn p) (padded w)) := by
  intro j
  obtain ⟨i,rfl⟩ := e.onto j
  obtain ⟨l,u⟩ := (meet_test (table_local dp) (table_cont dp) r).mp h i
  refine ⟨e.nn l,?_⟩
  intro w
  obtain ⟨v,rfl⟩ := e.onto w
  rw [e.pad,e.table dp,e.depth]
  exact u v

theorem compact_hits {r : Real I} {p t : Fn I} (dp : Inside p) (dt : Inside t)
    (h : ∀ x, ∃ y, Decodes r (tableMap p y) (tableMap t x)) :
    ∀ w n, ∃ v, ReadsPrefix (e.real r) (tableMap (e.fn p) (padded v))
      (tableMap (e.fn t) (padded w)) n := by
  intro w n
  obtain ⟨i,rfl⟩ := e.onto w
  obtain ⟨j,rfl⟩ := e.onto n
  obtain ⟨y,hy⟩ := h (padded i)
  let b := tableMap t (padded i)
  let a := tableMap p y
  have d (k) : ∃ l, ∀ z, Agree a z l → ReadsPrefix r z b k := by
    apply D.ind (r:=fun k => ∃ l, ∀ z, Agree a z l → ReadsPrefix r z b k) _ _ _ k
    · apply D.exN
      apply allReals
      have v := RV.view (V.last (base I).up)
      apply D.imp (dagree (RV.const _) v (Num.norm (V.last _).up))
      unfold ReadsPrefix OutputAt
      apply D.allN; apply D.imp; · fd
      apply D.exN; apply D.and
      · have q := Num.norm (V.last (base I).up.up.up)
        have t := Num.norm (V.last (base I).up.up).up
        exact ((Num.const 1).cp (t.cp ((((RV.const b).bit.call t)).cp q))).v.mem (V.const r.v)
      exact dfits v.up.up (Num.norm (V.last _))
    · exact ⟨0,fun _ _ m hm => (lt0 _ hm).elim⟩
    intro m ih
    obtain ⟨l,hl⟩ := ih
    obtain ⟨v,hv,fv⟩ := hy m
    refine ⟨plus l (lo v),?_⟩
    intro z eq k lt
    rcases ltS.mp lt with rfl|u
    · exact ⟨v,hv,fv.transfer eq (leQ _ _)⟩
    · exact hl _ (eq.short (leP _ _)) _ u
  obtain ⟨l,hl⟩ := d j
  obtain ⟨k,hk⟩ := table_cont dp y l
  refine ⟨e.nn (initial y k),?_⟩
  rw [e.pad,e.pad,e.table dp,e.table dt,e.read_prefix]
  exact hl _ (hk _ (sample y k))

theorem compact_up {r : Real I} {s : Fn M} (ds : Inside s) (c : Codes s (e.real r))
    {a p m t : Fn I} (hp : Tree a p) (ht : Tree m t)
    (meet : ∀ x, Gdelta r (tableMap p x))
    (hit : ∀ x, ∃ y, Decodes r (tableMap p y) (tableMap t x))
    (acc : ∀ n x y, Accuracy m n x y (tableMap t x) (tableMap t y)) :
    (∀ x, Domain s (tableMap (e.fn p) x)) ∧
    (∀ x, ∃ y, lift s (tableMap (e.fn p) y) = tableMap (e.fn t) x) ∧
    ∀ n x y, Accuracy (e.fn m) n x y (tableMap (e.fn t) x) (tableMap (e.fn t) y) := by
  apply (coded_compact_test ds c (e.tree_up hp) (e.tree_up ht)).mpr
  refine ⟨e.meets hp.2.1 meet,e.compact_hits hp.2.1 ht.2.1 hit,?_⟩
  intro n v w
  obtain ⟨i,rfl⟩ := e.onto n
  obtain ⟨j,rfl⟩ := e.onto v
  obtain ⟨k,rfl⟩ := e.onto w
  rw [e.pad,e.pad,e.table ht.2.1,e.table ht.2.1,e.accurate ht.1]
  exact acc _ _ _

/-- Both trees and the entire common compact image are interpreted at
the ambient model, including on streams absent from the inner model. -/
theorem family_up {r : Real I} {s : Fn M} {B J : M.obj} (bij : Bijection M B J)
    (ds : Strategy J s) (c : Codes s (e.real r))
    {a p m t : Fn I} (hp : Tree a p) (ht : Tree m t)
    (rp : Reduces p) (rt : Reduces t)
    (meet : ∀ x, Gdelta r (tableMap p x))
    (hit : ∀ x, ∃ y, Decodes r (tableMap p y) (tableMap t x))
    (acc : ∀ n x y, Accuracy m n x y (tableMap t x) (tableMap t y)) :
    Tree (e.fn a) (e.fn p) ∧ Tree (e.fn m) (e.fn t) ∧
    Reduces (e.fn p) ∧ Reduces (e.fn t) ∧
    (∀ x, Domain s (tableMap (e.fn p) x)) ∧
    (∀ x, ∃ y, lift s (tableMap (e.fn p) y) = tableMap (e.fn t) x) ∧
    (∀ x, M.mem (cls (tableMap (e.fn t) x)) B) ∧
    ∀ n x y, Accuracy (e.fn m) n x y (tableMap (e.fn t) x) (tableMap (e.fn t) y) := by
  obtain ⟨d,h,u⟩ := e.compact_up ds.1 c hp ht meet hit acc
  refine ⟨e.tree_up hp,e.tree_up ht,(e.reduction hp.2.1).mpr rp,
    (e.reduction ht.2.1).mpr rt,d,h,?_,u⟩
  intro x
  obtain ⟨y,eq⟩ := h x
  obtain ⟨z,hz,k⟩ := bij.total (tableMap (e.fn p) y)
  rw [← eq,bij.single _ _ _ (lifted ds (d y)) k]
  exact hz

end Layer
end IU823FO.CM642
end
