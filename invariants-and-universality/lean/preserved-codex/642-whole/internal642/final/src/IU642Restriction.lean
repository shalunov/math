import IU642Absoluteness

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {I : Model.{u}} {M : Model.{v}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def DenseTests (r : Real M) :=
  ∀ j v, ∃ a, Fits a v ∧ TestAt r j a

def Enters (r : Real M) (j v t : N M) :=
  lo v < lo t ∧ Pre v t ∧ AtDepth r j (lo t) (padded t)

theorem enters (r : Real M) (d : DenseTests r) (j v : N M) :
    ∃ t, Enters r j v t := by
  obtain ⟨a,f,w,u,h⟩ := d j v
  let l := S (plus (lo v) (lo w))
  let t := put v (initial a l)
  have lt : lo v < l := ltS.mpr (leP _ _)
  have len : lo t = l := by rw [show t = put v (initial a l) from rfl,
    size_put,stop,initial,lo_tab,ite_eq_left lt]
  have ft : Fits a t := by
    intro i hi
    have il : i < l := len ▸ hi
    change bit a i = bool (look (put v (initial a l)) i)
    rw [look_put hi]
    split
    next iv => exact f i iv
    next => exact initialFits a l i (by rw [initial,lo_tab]; exact il)
  have wl : lo w ≤ lo t := len.symm ▸ ll (leQ _ _) (.inr (next _))
  exact ⟨t,grow _ _,prePut _ _,w,wl,u,h.transfer (ft.compare (paddedFits t)) wl⟩

theorem denters (r : Real M) {Γ : Type v} {A : Ctx M Γ} {j x y : Γ → N M}
    (a : Num A j) (b : Num A x) (c : Num A y) :
    D A (fun z => Enters r (j z) (x z) (y z)) := by
  unfold Enters AtDepth
  apply D.and (b.lo.lt c.lo)
  apply D.and (D.pre b c)
  apply D.exN; apply D.and; · fd
  apply D.and; · fd
  exact dfits (dpadded c.up) (Num.norm (V.last _))

def extendAt (r : Real M) (j v : N M) := least (Enters r j v)
theorem extendStep (r : Real M) : Step (extendAt r) := by
  intro Γ A j w a b
  apply Num.pick (r:=fun z => First (Enters r (j z) (w z)))
  unfold First
  have m := Num.norm (V.last A)
  have n := Num.norm (V.last A.up)
  exact (denters r a.up b.up m).and
    (D.allN (r:=fun (x : Γ × M.obj) k => k < asN M x.2 → ¬ Enters r (j x.1) (w x.1) k)
      ((n.lt m.up).imp (denters r a.up.up b.up.up n).neg))

theorem dense_gdelta {r : Real M} (d : DenseTests r) (v : N M) :
    ∃ a, Fits a v ∧ Gdelta r a := by
  let w := iter v (extendAt r)
  have dw : Inside w := graph_exists (Num.iter (s:=fun _ => extendAt r)
    (Num.const v) (Num.norm (V.root M))
    (extendStep r (Num.norm (V.last _).up) (Num.norm (V.last _))))
  have h (j) : Enters r j (w j) (w (S j)) := by
    have e : w (S j) = extendAt r j (w j) := iter_succ _ (extendStep r) _
    rw [e]
    exact (least_spec (P:=Enters r j (w j))
      (denters r (Num.const _) (Num.const _) (Num.norm (V.root _))) (enters r d j _)).1
  have ch : Chain w := ⟨dw,fun j => (h j).1,fun j => (h j).2.1⟩
  have raw : Inside (lim w) := graph_exists
    (((FnV.fixed dw).call (Num.norm (V.root M)).s).look (Num.norm (V.root M)))
  let a := tape (lim w)
  have fits (j) : Fits a (w j) :=
    fun i hi => (raw.bit_tape i).trans (congrArg bool (ch.readout hi))
  refine ⟨a,?_,fun j => ?_⟩
  · have e : w 0 = v := iter_zero _ (extendStep r)
    exact e ▸ fits 0
  · obtain ⟨t,_,u,f⟩ := (h j).2.2.extend ((paddedFits _).compare (fits (S j)))
    exact ⟨t,u,f⟩

def fromCode (r a : Real M) :=
  tape (fun i => if OutputAt r a i 1 then 1 else 0)
theorem read_local (r : Real M) : MapCode (fromCode r) := by
  intro Γ A x a
  apply FnV.tape; unfold FnV
  apply Num.cond
  · unfold OutputAt
    apply D.exN; apply D.and; · fd
    exact dfits a.up.up (Num.norm (V.last _))
  · exact Num.const _
  · exact Num.const _

theorem read_bit_code (r a : Real M) (i : N M) :
    bit (fromCode r a) i = if OutputAt r a i 1 then 1 else 0 := by
  have h : Inside (fun j => if OutputAt r a j 1 then 1 else 0) := by
    apply graph_exists
    apply Num.cond
    · unfold OutputAt
      apply D.exN; apply D.and; · fd
      exact dfits (RV.const a) (Num.norm (V.last _))
    · exact Num.const _
    · exact Num.const _
  rw [fromCode,h.bit_tape]; split <;> simp

namespace Layer
variable (e : Layer I M) {s : Fn M} {r : Real I}

theorem down_dense (ds : Inside s) (c : Codes s (e.real r)) : DenseTests r := by
  intro j v
  obtain ⟨x,hx,h⟩ := dense_domain ds (e.nn v)
  obtain ⟨w,u,t⟩ := (c.test _ _).mpr (h (e.nn j))
  let l := plus (lo (e.nn v)) (lo w)
  obtain ⟨z,eq⟩ := e.onto (initial x l)
  have k : Agree x (e.real (padded z)) l := by
    have f := sample x l
    rwa [eq,e.pad] at f
  exact ⟨padded z,(e.fit _ _).mp (hx.transfer k (leP _ _)),
    (e.test_at _ _ _).mp ⟨w,u,t.transfer k (leQ _ _)⟩⟩

theorem compatible (ds : Inside s) (c : Codes s (e.real r))
    {a : Real I} (d : Gdelta r a) :
    e.real (fromCode r a) = lift s (e.real a) := by
  have k := (c.domain _).mp ((e.open_set _ _).mpr d)
  apply Real.by_bit
  intro n
  obtain ⟨i,rfl⟩ := e.onto n
  rw [← e.digit,read_bit_code]
  have u : OutputAt r a i 1 ↔ bit (lift s (e.real a)) (e.nn i) = 1 := by
    rw [← e.output_at,e.one,c.out ds k]
  by_cases t : OutputAt r a i 1
  · rw [ite_eq_left t,e.one,u.mp t]
  · rw [ite_eq_right t,e.zero]
    have p := mt u.mpr t
    unfold bit at p ⊢
    split
    next x => exact (p (ite_eq_left x)).elim
    next => rfl

theorem agreement (a b : Real I) (n : N I) :
    Agree (e.real a) (e.real b) (e.nn n) ↔ Agree a b n := by
  unfold Agree
  apply e.allN; intro i
  rw [e.lt,← e.digit,← e.digit,e.eq]

/-- Only the real code needs to belong to the inner model. Neither
the strategy nor the quotient bijection is assumed to be in its range. -/
theorem recover (ds : Inside s) (c : Codes s (e.real r)) (good : Sound (e.real r)) :
    DenseTests r ∧ (∀ v, ∃ a, Fits a v ∧ Gdelta r a) ∧
    (∀ a, Gdelta r a → Decodes r a (fromCode r a)) ∧
    (∀ a, Gdelta r a → ∀ n, ∃ l, ∀ b, Gdelta r b → Agree a b l →
      Agree (fromCode r a) (fromCode r b) n) ∧
    ∀ a b, Gdelta r a → Gdelta r b → (Harm a b ↔ Harm (fromCode r a) (fromCode r b)) := by
  have d := e.down_dense ds c
  have q (a) (ha : Gdelta r a) := (c.domain _).mp ((e.open_set _ _).mpr ha)
  have value (a) (ha : Gdelta r a) : Decodes r a (fromCode r a) :=
    (e.decodes _ _ _).mp ((c.exact ds (q a ha) _).mpr (e.compatible ds c ha).symm)
  refine ⟨d,dense_gdelta d,value,?_,fun a b u v =>
    (e.sound_iff _).mp good _ _ _ _ u (value a u) v (value b v)⟩
  intro a ha n
  obtain ⟨l,h⟩ := continuous_on ds (q a ha) (e.nn n)
  obtain ⟨k,rfl⟩ := e.onto l
  refine ⟨k,fun b hb ab => ?_⟩
  rw [← e.agreement,e.compatible ds c ha,e.compatible ds c hb]
  exact h _ ((e.agreement _ _ _).mpr ab)

end Layer

/-- Every strict binary prefix extension is available as a move, even
when the old natural-word code contains noncanonical positive digits. -/
theorem extend_word {a : Real M} {w : N M} (h : Fits a w) (n : N M) (hn : lo w < n) :
    lo (put w (initial a n)) = n ∧ Fits a (put w (initial a n)) := by
  have l : lo (put w (initial a n)) = n := by
    rw [size_put,stop,initial,lo_tab,ite_eq_left hn]
  refine ⟨l,?_⟩
  intro i hi
  rw [look_put hi]
  split
  next k => exact h i k
  next => exact initialFits a n i (by rw [initial,lo_tab]; exact l ▸ hi)

theorem legal_round {a : Real M} {w : N M} (h : Fits a w)
    {j k : N M} (hj : lo w < j) (hk : j < k) (b : N M) :
    ∃ p q, lo (put w p) = j ∧ Fits a (put w p) ∧
      lo (put (put w p) (lo q)) = k ∧ Fits a (put (put w p) (lo q)) ∧
      bool (hi q) = bool b := by
  obtain ⟨l,t⟩ := extend_word h _ hj
  obtain ⟨m,u⟩ := extend_word t k (by rwa [l])
  refine ⟨initial a j,cp (initial a k) b,l,t,?_⟩
  rw [lo_cp,hi_cp]
  exact ⟨m,u,rfl⟩

/-- The full-set parameter is internal to M. For every inner layer
containing the real parameter, its local reduction agrees literally at
the shared streams. There is no assumption that J belongs to that layer. -/
theorem lifting_transfer (ad : AD M) {B : M.obj} (h : Full M B) :
    ∃ (J : M.obj) (s : Fn M) (r : Real M),
      Bijection M B J ∧ Strategy J s ∧ Codes s r ∧ Sound r ∧
      (∀ a, Gdelta r a → Rel J a (lift s a) ∧ M.mem (cls (lift s a)) B) ∧
      ∀ (I : Model.{u}) (e : Layer I M) (p : Real I), e.real p = r →
        DenseTests p ∧ (∀ v, ∃ a, Fits a v ∧ Gdelta p a) ∧
        (∀ a, Gdelta p a → e.real (fromCode p a) = lift s (e.real a)) ∧
        (∀ a, Gdelta p a → ∀ n, ∃ l, ∀ b, Gdelta p b → Agree a b l →
          Agree (fromCode p a) (fromCode p b) n) ∧
        (∀ a b, Gdelta p a → Gdelta p b → (Harm a b ↔ Harm (fromCode p a) (fromCode p b))) ∧
        ∀ (rev : Bool) (K : N I), ∃ R, Ranked (Failure p rev K) R := by
  obtain ⟨J,s,r,j,d,c,t,_,_,u,_⟩ := full_lift_tests ad h
  refine ⟨J,s,r,j,d,c,u,t,?_⟩
  intro I e p eq
  have cp : Codes s (e.real p) := by rwa [eq]
  have good : Sound (e.real p) := by rwa [eq]
  obtain ⟨a,b,_,m,k⟩ := e.recover d.1 cp good
  exact ⟨a,b,fun _ ha => e.compatible d.1 cp ha,m,k,
    (ranking_test p).mp ((e.sound_iff p).mp good)⟩

end IU823FO.CM642
