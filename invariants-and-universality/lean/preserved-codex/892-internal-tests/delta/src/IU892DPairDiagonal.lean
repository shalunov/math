import IU892DPairIter

/-! Enumerate omega × omega in the model by walking successive diagonals.
An induction on the time of a visit proves that its right neighbor is
also visited. No arithmetic on external indices is used. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Pairing
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w d x z f i j a b r p q : M}

def Diag (p q z : M) : Prop :=
  ∃ a b t, OP p a b ∧ Succ t b ∧
    ((a = z ∧ OP q t z) ∨ ∃ c, Succ a c ∧ OP q c t)

theorem diagD (p q z : α) : D fun v : α → M => Diag (v p) (v q) (v z) := by
  unfold Diag
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.OP; apply D.conj; apply D.Succ
  apply D.disj; apply D.conj; apply D.eq; apply D.OP; apply D.ex; apply D.conj; apply D.Succ
  apply D.OP

theorem diag_unique (Z : ZF M) (hz : EmptySet z) (h : Diag p q z) (k : Diag p r z) :
    q = r := by
  obtain ⟨a,b,t,hp,ht,hq⟩ := h
  obtain ⟨a',b',t',hp',ht',hr⟩ := k
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  have e := succ_eq Z ht' ht
  subst t'
  rcases hq with ⟨e,hq⟩ | ⟨c,hc,hq⟩ <;> rcases hr with ⟨e',hr⟩ | ⟨c',hc',hr⟩
  · exact Z.uniqOp hq hr
  · subst a
    exact (hz c' ((hc' c').mpr (.inr rfl))).elim
  · subst a
    exact (hz c ((hc c).mpr (.inr rfl))).elim
  · have hh := pred_eq Z hc' hc
    subst c'
    exact Z.uniqOp hq hr

theorem walk (Z : ZF M) (hw : Omega w) (hz : EmptySet z) (hzw : z ∈ₘ w)
    (hd : ProductOf d w w) :
    ∃ r, MapTo r w d ∧ (∃ p, Get r z p ∧ OP p z z) ∧
      ∀ i j p q, Get r i p → Succ j i → Diag p q z → Get r j q := by
  obtain ⟨f,hf,h⟩ := Z.makeMap d d
    (fun e => Diag (e fstV) (e sndV) (e (par z))) (by apply diagD) (by
      intro p hp
      obtain ⟨a,b,ha,hb,hp'⟩ := (hd p).mp hp
      obtain ⟨t,ht⟩ := Z.succ b
      have htw := hw.1.2 b t hb ht
      have hx : ∃ q, q ∈ₘ d ∧ Diag p q z := by
        rcases cases_nat Z hw hz ha with e | ⟨c,hc,hs⟩
        · obtain ⟨q,hq⟩ := Z.op t z
          exact ⟨q,hd.get htw hzw hq,a,b,t,hp',ht,.inl ⟨e,hq⟩⟩
        · obtain ⟨q,hq⟩ := Z.op c t
          exact ⟨q,hd.get hc htw hq,a,b,t,hp',ht,.inr ⟨c,hs,hq⟩⟩
      obtain ⟨q,hq,hstep⟩ := hx
      exact ⟨q,⟨hq,hstep⟩,fun _ k => diag_unique Z hz k.2 hstep⟩)
  obtain ⟨p₀,hp₀⟩ := Z.op z z
  obtain ⟨r,hr,hc⟩ := iterate Z hw hz hzw (hd.get hzw hzw hp₀) hf
  refine ⟨r,hr,⟨p₀,hc.1,hp₀⟩,?_⟩
  intro i j p q hi hj hq
  obtain ⟨q',hq'⟩ := hf.total (hr.range hi)
  have e : q' = q := diag_unique Z hz (h p q' hq') hq
  subst q'
  exact hc.2 i j p q hi hj hq'

def Listed (r a b : M) : Prop := ∃ i p, Get r i p ∧ OP p a b

theorem listedD (r a b : α) : D fun v : α → M => Listed (v r) (v a) (v b) := by
  unfold Listed
  apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.OP

theorem covers (Z : ZF M) (hw : Omega w) (hz : EmptySet z)
    (hd : ProductOf d w w) (hr : MapTo r w d)
    (h0 : ∃ p, Get r z p ∧ OP p z z)
    (hm : ∀ i j p q, Get r i p → Succ j i → Diag p q z → Get r j q) :
    ∀ a b, a ∈ₘ w → b ∈ₘ w → Listed r a b := by
  have start {b t : M} (h : Listed r z b) (ht : Succ t b) : Listed r t z := by
    obtain ⟨i,p,hi,hp⟩ := h
    obtain ⟨j,hj⟩ := Z.succ i
    obtain ⟨q,hq⟩ := Z.op t z
    exact ⟨j,q,hm i j p q hi hj ⟨z,b,t,hp,ht,.inl ⟨rfl,hq⟩⟩,hq⟩
  have shift {a b c t : M} (h : Listed r a b) (hc : Succ a c) (ht : Succ t b) :
      Listed r c t := by
    obtain ⟨i,p,hi,hp⟩ := h
    obtain ⟨j,hj⟩ := Z.succ i
    obtain ⟨q,hq⟩ := Z.op c t
    exact ⟨j,q,hm i j p q hi hj ⟨a,b,t,hp,ht,.inr ⟨c,hc,hq⟩⟩,hq⟩
  obtain ⟨p₀,hp₀,e₀⟩ := h0
  have orig : Listed r z z := ⟨z,p₀,hp₀,e₀⟩
  have right : ∀ i, i ∈ₘ w → ∀ p a b t, Get r i p → OP p a b → Succ t a → Listed r t b := by
    refine hw.induct Z (fun e => ∀ p a b t,
      Get (e (param r)) (e arg) p → OP p a b → Succ t a → Listed (e (param r)) t b) ?_ ?_ ?_
    · apply D.all; apply D.all; apply D.all; apply D.all
      apply D.imp; apply D.Get; apply D.imp; apply D.OP; apply D.imp; apply D.Succ; apply listedD
    · intro i hi p a b t hp he ht
      have h := Z.uniqEmpty hi hz
      subst i
      have h' := hr.single hp hp₀
      subst p
      obtain ⟨rfl,rfl⟩ := e₀.inj he
      exact start orig ht
    · intro i j hi hj ih q a b t hq he ht
      obtain ⟨p,hp⟩ := hr.total hi
      obtain ⟨m,n,hmw,_,ep⟩ := (hd p).mp (hr.range hp)
      obtain ⟨s,hs⟩ := Z.succ n
      obtain ⟨u,hu⟩ := Z.succ m
      have up : Listed r u n := ih p m n u hp ep hu
      rcases cases_nat Z hw hz hmw with e | ⟨c,_,hc⟩
      · subst m
        obtain ⟨q',he'⟩ := Z.op s z
        have hh := hr.single hq (hm i j p q' hp hj ⟨z,n,s,ep,hs,.inl ⟨rfl,he'⟩⟩)
        subst q'
        obtain ⟨rfl,rfl⟩ := he'.inj he
        exact start (shift up hu hs) ht
      · obtain ⟨q',he'⟩ := Z.op c s
        have hh := hr.single hq (hm i j p q' hp hj ⟨m,n,s,ep,hs,.inr ⟨c,hc,he'⟩⟩)
        subst q'
        obtain ⟨rfl,rfl⟩ := he'.inj he
        have e := succ_eq Z ht hc
        subst t
        exact shift up hu hs
  have raise {a b t : M} (h : Listed r a b) (ht : Succ t a) : Listed r t b := by
    obtain ⟨i,p,hi,he⟩ := h
    exact right i (hr.1.domain hi) p a b t hi he ht
  intro a b ha hb
  have left : Listed r z b := by
    refine hw.induct Z (fun e => Listed (e (param r)) (e (param z)) (e arg))
      (by apply listedD) ?_ ?_ b hb
    · intro i hi
      exact (Z.uniqEmpty hz hi) ▸ orig
    · intro i j _ hj ih
      obtain ⟨o,ho⟩ := Z.succ z
      exact shift (raise ih ho) ho hj
  refine hw.induct Z (fun e => Listed (e (param r)) (e arg) (e (param b)))
    (by apply listedD) ?_ (fun _ _ _ hj ih => raise ih hj) a ha
  intro i hi
  have he := Z.uniqEmpty hi hz
  subst i
  exact left

theorem pairs (Z : ZF M) (hw : Omega w) :
    ∃ d r, ProductOf d w w ∧ MapTo r w d ∧ ∀ x, x ∈ₘ d → ∃ n, Get r n x := by
  obtain ⟨d,hd⟩ := Z.product w w
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨r,hr,ho,hm⟩ := walk Z hw hz hzw hd
  refine ⟨d,r,hd,hr,fun x hx => ?_⟩
  obtain ⟨a,b,ha,hb,he⟩ := (hd x).mp hx
  obtain ⟨i,p,hi,hp⟩ := covers Z hw hz hd hr ho hm a b ha hb
  exact ⟨i,Z.uniqOp hp he ▸ hi⟩

#check pairs
#print axioms diagD
#print axioms diag_unique
#print axioms walk
#print axioms listedD
#print axioms covers
#print axioms pairs
end IU.SmallTests.Pairing
