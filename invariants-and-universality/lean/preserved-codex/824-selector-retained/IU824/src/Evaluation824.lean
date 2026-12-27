import Circuit824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
open IU16410
namespace Brief824
universe u v
variable {M : Sets.{u}} {N : Sets.{v}}
namespace Circuit
open Syntax

def bitAt (M : Sets.{u}) (x r a k : M.obj) :=
  (a = M.empty ∧ M.app x k = M.one) ∨ (a = M.one ∧ M.app r k = M.one)

def labels (M : Sets.{u}) (x r A B : M.obj) :=
  (∀ i, M.mem i A ↔ ∃ a k, idx M a k i ∧ bitAt M x r a k) ∧
  (∀ i, M.mem i B ↔ ∃ a k, idx M a k i ∧ ¬ M.mem a M.two)

def correct (M : Sets.{u}) (p x r V : M.obj) :=
  M.sub V M.omega ∧ ∀ a k i, idx M a k i → (M.mem i V ↔
    (a = M.empty ∧ M.app x k = M.one) ∨ (a = M.one ∧ M.app r k = M.one) ∨
    (¬ M.mem a M.two ∧ ∀ l, edge M p i l → ¬ M.mem l V))

theorem labels_exist (h : ZF M) {x r : M.obj} (hx : real M x) (hr : real M r) :
    ∃ A B, labels M x r A B := by
  let f := someQ (someQ (both (index 3 1 0 2) (either
    (both (.eq 1 4) (cell 5 0 7)) (both (.eq 1 7) (cell 6 0 7)))))
  let g := someQ (someQ (both (index 3 1 0 2) (neg (.mem 1 4))))
  let s := push M.omega (push M.empty (push x (push r fun _ => M.one)))
  let t := push M.omega fun _ => M.two
  have fe : ∀ i, f.holds M.mem (push i s) ↔ ∃ a k, idx M a k i ∧ bitAt M x r a k := by
    intro i
    unfold f
    rw [some_ok]
    apply exists_congr
    intro a
    rw [some_ok]
    apply exists_congr
    intro k
    rw [both_ok,index_ok h _ _ _ _ _ rfl,either_ok,both_ok,both_ok,
      eq_ok,eq_ok,cell_ok _ h,cell_ok _ h]
    change (idx M a k i ∧ ((a = M.empty ∧ M.atPair x k M.one) ∨
      (a = M.one ∧ M.atPair r k M.one))) ↔ _
    apply and_congr_right
    intro u
    have celliff : ∀ y, real M y → (M.atPair y k M.one ↔ M.app y k = M.one) := by
      intro y hy
      exact ⟨fun e => (h.fmap hy e).2,fun e => e ▸ (hy.2 _ u.2.1).2⟩
    rw [celliff _ hx,celliff _ hr]
    rfl
  have ge : ∀ i, g.holds M.mem (push i t) ↔ ∃ a k, idx M a k i ∧ ¬ M.mem a M.two := by
    intro i
    unfold g
    rw [some_ok]
    apply exists_congr
    intro a
    rw [some_ok]
    apply exists_congr
    intro k
    rw [both_ok,index_ok h _ _ _ _ _ rfl,neg_ok,mem_ok]
    rfl
  obtain ⟨A,ha⟩ := h.separation f s M.omega
  obtain ⟨B,hb⟩ := h.separation g t M.omega
  refine ⟨A,B,?_,?_⟩
  · intro i
    rw [ha,fe]
    exact ⟨And.right,fun e => ⟨by obtain ⟨_,_,u,_⟩ := e; exact u.2.2.1,e⟩⟩
  · intro i
    rw [hb,ge]
    exact ⟨And.right,fun e => ⟨by obtain ⟨_,_,u,_⟩ := e; exact u.2.2.1,e⟩⟩

theorem output_of_correct {p x r V E A B : M.obj} (h : ZF M) (recE : records M p E)
    (lab : labels M x r A B) (val : correct M p x r V) :
    output M E A B V V := by
  intro t
  constructor
  · intro ht
    have nt := val.1 _ ht
    refine ⟨nt,?_⟩
    obtain ⟨a,k,u⟩ := Address.address h t nt
    rcases (val.2 a k t u).mp ht with b | b | ⟨gen,f⟩
    · exact .inl ((lab.1 t).mpr ⟨a,k,u,.inl b⟩)
    · exact .inl ((lab.1 t).mpr ⟨a,k,u,.inr b⟩)
    · exact .inr ⟨(lab.2 t).mpr ⟨a,k,u,gen⟩,
        fun w nw tw => f _ ((recE t w nt nw).mp tw)⟩
  · rintro ⟨nt,ht⟩
    rcases ht with b | ⟨gen,f⟩
    · obtain ⟨a,k,u,b'⟩ := (lab.1 _).mp b
      apply (val.2 _ _ _ u).mpr
      exact b'.elim Or.inl (fun q => .inr (.inl q))
    · obtain ⟨a,k,u,d⟩ := (lab.2 _).mp gen
      apply (val.2 _ _ _ u).mpr
      refine .inr (.inr ⟨d,?_⟩)
      intro w e
      obtain ⟨m,idxm,hm⟩ := e
      exact f w idxm.2.1 ((recE _ _ nt idxm.2.1).mpr ⟨m,idxm,hm⟩)
end Circuit

namespace Inner
open Circuit
variable (j : Inner N M)
theorem bit_iff {x r a k : N.obj} (hx : real N x) (hr : real N r) (nk : nat N k) :
    bitAt M (j.i x) (j.i r) (j.i a) (j.i k) ↔ bitAt N x r a k := by
  simp only [bitAt,j.app hx nk,j.app hr nk,← j.one,← j.empty,j.eq_iff]

theorem labels_up {x r A B : N.obj} (hx : real N x) (hr : real N r) (lab : labels N x r A B) :
    labels M (j.i x) (j.i r) (j.i A) (j.i B) := by
  constructor
  · intro t
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := j.unpack ht
      obtain ⟨a,k,u,b⟩ := (lab.1 _).mp hi
      exact ⟨_,_,(j.idx_iff ..).mpr u,(j.bit_iff hx hr u.2.1).mpr b⟩
    · rintro ⟨a,k,u,b⟩
      obtain ⟨i,_,rfl⟩ := j.nat_back u.2.2.1
      obtain ⟨c,_,rfl⟩ := j.nat_back u.1
      obtain ⟨l,nl,rfl⟩ := j.nat_back u.2.1
      exact (j.mem ..).mpr ((lab.1 i).mpr ⟨c,l,(j.idx_iff ..).mp u,(j.bit_iff hx hr nl).mp b⟩)
  · intro t
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := j.unpack ht
      obtain ⟨a,k,u,b⟩ := (lab.2 _).mp hi
      exact ⟨_,_,(j.idx_iff ..).mpr u,by rw [← j.two,j.mem];exact b⟩
    · rintro ⟨a,k,u,b⟩
      obtain ⟨i,_,rfl⟩ := j.nat_back u.2.2.1
      obtain ⟨c,_,rfl⟩ := j.nat_back u.1
      obtain ⟨l,_,rfl⟩ := j.nat_back u.2.1
      rw [← j.two,j.mem] at b
      exact (j.mem ..).mpr ((lab.2 i).mpr ⟨c,l,(j.idx_iff ..).mp u,b⟩)

theorem output_up {E A B V : N.obj} (p : output N E A B V V) :
    output M (j.i E) (j.i A) (j.i B) (j.i V) (j.i V) := by
  have eq : ∀ i, truth M (j.i E) (j.i A) (j.i B) (j.i V) (j.i i) ↔ truth N E A B V i := by
    intro i
    unfold truth
    rw [j.mem,j.mem]
    apply or_congr_right
    apply and_congr_right
    intro _
    constructor
    · exact fun e w nw iw wv =>
        e _ ((j.nat_iff ..).mpr nw) ((j.at_pair ..).mpr iw) ((j.mem ..).mpr wv)
    · intro e w nw iw wv
      obtain ⟨k,nk,rfl⟩ := j.nat_back nw
      exact e k nk ((j.at_pair ..).mp iw) ((j.mem ..).mp wv)
  intro t
  constructor
  · intro e
    obtain ⟨i,hi,rfl⟩ := j.unpack e
    rw [j.nat_iff,eq,← p i]
    exact hi
  · rintro ⟨nt,tt⟩
    obtain ⟨i,ni,rfl⟩ := j.nat_back nt
    exact (j.mem ..).mpr ((p i).mpr ⟨ni,(eq i).mp tt⟩)

theorem correct_iff {p x r V : N.obj} (hp : real N p) (hx : real N x) (hr : real N r) :
    correct M (j.i p) (j.i x) (j.i r) (j.i V) ↔ correct N p x r V := by
  have rule : ∀ a k i, idx N a k i →
      ((M.mem (j.i i) (j.i V) ↔
        (j.i a = M.empty ∧ M.app (j.i x) (j.i k) = M.one) ∨
        (j.i a = M.one ∧ M.app (j.i r) (j.i k) = M.one) ∨
        (¬ M.mem (j.i a) M.two ∧ ∀ l, edge M (j.i p) (j.i i) l → ¬ M.mem l (j.i V))) ↔
       (N.mem i V ↔
        (a = N.empty ∧ N.app x k = N.one) ∨ (a = N.one ∧ N.app r k = N.one) ∨
        (¬ N.mem a N.two ∧ ∀ l, edge N p i l → ¬ N.mem l V))) := by
    intro a k i ind
    have all : (∀ l, edge M (j.i p) (j.i i) l → ¬ M.mem l (j.i V)) ↔
        (∀ l, edge N p i l → ¬ N.mem l V) := by
      constructor
      · exact fun e l il lv => e _ ((j.edge_iff hp ..).mpr il) ((j.mem ..).mpr lv)
      · intro e l il lv
        obtain ⟨d,hd,rfl⟩ := j.unpack lv
        exact e _ ((j.edge_iff hp ..).mp il) hd
    simp only [all,j.app hx ind.2.1,j.app hr ind.2.1,← j.empty,← j.one,← j.two,j.eq_iff,j.mem]
  constructor
  · rintro ⟨sub,e⟩
    refine ⟨fun a ha => (j.nat_iff ..).mp (sub _ ((j.mem ..).mpr ha)),?_⟩
    exact fun a k i ind => (rule _ _ _ ind).mp (e _ _ _ ((j.idx_iff ..).mpr ind))
  · rintro ⟨sub,e⟩
    constructor
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := j.unpack ht
      exact (j.nat_iff ..).mpr (sub u hu)
    · intro a k i ind
      obtain ⟨c,_,rfl⟩ := j.nat_back ind.1
      obtain ⟨l,_,rfl⟩ := j.nat_back ind.2.1
      obtain ⟨u,_,rfl⟩ := j.nat_back ind.2.2.1
      have old := (j.idx_iff ..).mp ind
      exact (rule c l u old).mpr (e _ _ _ old)

/-- Absoluteness of the literal evaluation in Candidate. In the downward
direction a witness truth set need not have been given in the inner model.
The inner fixed point agrees with it by outer well-foundedness. -/
theorem eval_iff {p x r : N.obj} (hp : code N p) (hx : real N x) (hr : real N r) (k : N.obj) :
    eval M (j.i p) (j.i x) (j.i r) (j.i k) ↔ eval N p x r k := by
  constructor
  · rintro ⟨V,t,sub,ind,vt,val⟩
    obtain ⟨i,_,rfl⟩ := j.nat_back ind.2.2.1
    obtain ⟨E,recE⟩ := j.inside.graph_exists hp.1
    obtain ⟨A,B,lab⟩ := labels_exist j.inside hx hr
    have w := (code_record hp.1 recE).mp hp
    obtain ⟨W,out⟩ := fixed j.inside w A B
    have val' : correct M (j.i p) (j.i x) (j.i r) V := ⟨sub,val⟩
    have outer := output_of_correct j.outside (j.records_up hp.1 recE) (j.labels_up hx hr lab) val'
    have wf' := (j.wf_iff ..).mpr w
    rw [j.omega] at wf'
    have eq := unique j.outside wf' outer (j.output_up out)
    subst V
    obtain ⟨old,oldval⟩ := (j.correct_iff hp.1 hx hr).mp val'
    rw [← j.two,j.idx_iff] at ind
    exact ⟨W,i,old,ind,(j.mem ..).mp vt,oldval⟩
  · rintro ⟨V,t,sub,ind,vt,val⟩
    obtain ⟨a,b⟩ := (j.correct_iff (V := V) hp.1 hx hr).mpr ⟨sub,val⟩
    exact ⟨_,_,a,by rw [← j.two]; exact (j.idx_iff ..).mpr ind,(j.mem ..).mpr vt,b⟩

theorem membership_iff {p x r : N.obj} (hp : code N p) (hx : real N x) (hr : real N r) :
    I M (j.i p) (j.i x) (j.i r) ↔ I N p x r := by
  unfold I
  rw [← j.empty,j.eval_iff hp hx hr]
end Inner
end Brief824
