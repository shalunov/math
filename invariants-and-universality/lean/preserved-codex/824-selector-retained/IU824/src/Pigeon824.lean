import Address824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
open IU16410
namespace Brief824.Address
universe u
variable {M : Sets.{u}} (h : ZF M)
open Syntax

def privateOutputs (M : Sets.{u}) (k g : M.obj) :=
  ∀ x, x = k ∨ M.mem x k → ∃ y, M.mem y k ∧ M.atPair g x y ∧
    ∀ z, z = k ∨ M.mem z k → M.atPair g z y → z = x
def enough (M : Sets.{u}) (k : M.obj) := ∀ g, ¬ privateOutputs M k g

include h
theorem pigeon : ∀ k, nat M k → enough M k := by
  let q : Formula := .all (neg (.all (.imp (either (.eq 0 2) (.mem 0 2))
    (someQ (both (.mem 0 3) (both (cell 2 1 0) (.all (.imp (either (.eq 0 4) (.mem 0 4))
      (.imp (cell 3 0 1) (.eq 0 2))))))))))
  refine h.omega_induction (enough M) q (fun _ => M.empty) ?_ ?_ ?_
  · intro k
    simp only [q,all_ok,neg_ok,imp_ok,either_ok,eq_ok,mem_ok,some_ok,both_ok,cell_ok _ h,
      push,enough,privateOutputs]
  · intro g f
    obtain ⟨y,hy,_⟩ := f _ (.inl rfl)
    exact h.empty_spec _ hy
  intro k nk ih g f
  obtain ⟨b,hb,_,ub⟩ := f _ (.inl rfl)
  let p := someQ (someQ (both (ord 2 1 0)
    (either (both (neg (.eq 0 4)) (cell 3 1 0)) (both (.eq 0 4) (cell 3 1 5)))))
  obtain ⟨G,hG⟩ := h.separation p (push g (push b fun _ => k))
    (M.power (M.power M.omega))
  have e : ∀ x y, nat M x → nat M y → (M.atPair G x y ↔
      ((y ≠ b ∧ M.atPair g x y) ∨ (y = b ∧ M.atPair g x k))) := by
    intro x y nx ny
    unfold Sets.atPair
    rw [hG]
    simp only [p,some_ok,both_ok,ord_ok _ h,either_ok,neg_ok,eq_ok,cell_ok _ h,push]
    constructor
    · rintro ⟨_,a,d,eq,u⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
      exact u
    · exact fun u => ⟨h.ordered_in nx ny,x,y,rfl,u⟩
  apply ih G
  intro x hx
  have sx := (h.succ_iff k x).mpr hx
  have nx := h.lt_nat (h.succ_nat nk) sx
  obtain ⟨y,hy,xy,uy⟩ := f x (.inr sx)
  have ne : y ≠ b := by
    intro eq
    subst y
    have u := ub x (.inr sx) xy
    exact h.no_loop _ (u ▸ sx)
  rcases (h.succ_iff ..).mp hy with yk | yk
  · subst y
    have bk := ((h.succ_iff ..).mp hb).resolve_left (Ne.symm ne)
    have nb := h.lt_nat nk bk
    refine ⟨b,bk,(e x b nx nb).mpr (.inr ⟨rfl,xy⟩),?_⟩
    intro z hz zb
    have sz := (h.succ_iff ..).mpr hz
    rcases (e z b (h.lt_nat (h.succ_nat nk) sz) nb).mp zb with t|t
    · exact False.elim (t.1 rfl)
    · exact uy _ (.inr sz) t.2
  · have ny := h.lt_nat nk yk
    refine ⟨y,yk,(e x y nx ny).mpr (.inl ⟨ne,xy⟩),?_⟩
    intro z hz zy
    have sz := (h.succ_iff ..).mpr hz
    rcases (e z y (h.lt_nat (h.succ_nat nk) sz) ny).mp zy with t|t
    · exact uy _ (.inr sz) t.2
    · exact False.elim (ne t.1)

/-- A proper internal subset of a finite set cannot be enumerated by
the same ordinal as that set. -/
theorem finite_strict {S T k z : M.obj} (nk : nat M k) (sub : M.sub S T)
    (inT : M.mem z T) (outS : ¬ M.mem z S) (a : M.Equinum k S) (b : M.Equinum k T) :
    False := by
  obtain ⟨f,mf,if',_⟩ := a
  obtain ⟨g,mg,_,sg⟩ := b
  let q := someQ (someQ (both (ord 2 1 0) (someQ
    (both (cell 5 1 0) (either (both (.eq 2 6) (.eq 0 7)) (cell 4 2 0))))))
  obtain ⟨G,hG⟩ := h.separation q (push f (push g (push k fun _ => z)))
    (M.power (M.power M.omega))
  have eq : ∀ x y, nat M x → nat M y → (M.atPair G x y ↔
      ∃ v, M.atPair g y v ∧ ((x = k ∧ v = z) ∨ M.atPair f x v)) := by
    intro x y nx ny
    unfold Sets.atPair
    rw [hG]
    simp only [q,some_ok,both_ok,ord_ok _ h,cell_ok _ h,either_ok,eq_ok,push]
    constructor
    · rintro ⟨_,i,j,e,w⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e
      exact w
    · exact fun u => ⟨h.ordered_in nx ny,x,y,rfl,u⟩
  have oldNe : ∀ x, M.mem x k → M.app f x ≠ z :=
    fun x hx e => outS (e ▸ (mf.2 x hx).1)
  apply pigeon h k nk G
  intro x hx
  have nx := h.lt_nat (h.succ_nat nk) ((h.succ_iff ..).mpr hx)
  rcases hx with rfl | xk
  · obtain ⟨y,hy,e⟩ := sg _ inT
    have ny := h.lt_nat nk hy
    refine ⟨y,hy,(eq _ _ nx ny).mpr ⟨_,(mg.2 _ hy).2,.inl ⟨rfl,e⟩⟩,?_⟩
    intro w hw wy
    have nw := h.lt_nat (h.succ_nat nk) ((h.succ_iff ..).mpr hw)
    obtain ⟨v,gv,alt⟩ := (eq _ _ nw ny).mp wy
    rcases alt with l | t
    · exact l.1
    · obtain ⟨wk,fw⟩ := h.fmap mf t
      exact False.elim (oldNe w wk (fw.trans (((h.fmap mg gv).2.symm).trans e)))
  · obtain ⟨y,hy,e⟩ := sg _ (sub _ (mf.2 _ xk).1)
    have ny := h.lt_nat nk hy
    refine ⟨y,hy,(eq _ _ nx ny).mpr ⟨_,(mg.2 _ hy).2,.inr (e.symm ▸ (mf.2 _ xk).2)⟩,?_⟩
    intro w hw wy
    have nw := h.lt_nat (h.succ_nat nk) ((h.succ_iff ..).mpr hw)
    obtain ⟨v,gv,alt⟩ := (eq _ _ nw ny).mp wy
    have vfx := ((h.fmap mg gv).2.symm).trans e
    rcases alt with l | t
    · exact False.elim (oldNe x xk (vfx.symm.trans l.2))
    · obtain ⟨wk,fw⟩ := h.fmap mf t
      exact if' w x wk xk (fw.trans vfx)

omit h in
theorem max_nat {a b c : M.obj} (ha : nat M a) (hb : nat M b) (e : MaxAt M a b c) : nat M c := by
  rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ha
  · exact hb

theorem trans {a b x y i j : M.obj} (hi : nat M i) (hj : nat M j)
    (s : before M x y a b) (t : before M i j x y) : before M i j a b := by
  obtain ⟨m,p⟩ := max_witness h s.1 s.2.1
  obtain ⟨n,q⟩ := max_witness h t.1 t.2.1
  obtain ⟨l,r⟩ := max_witness h hi hj
  have u := (raw h t.1 s.1 s.2.1 p q).mp s
  have v := (raw h hi t.1 t.2.1 q r).mp t
  apply (raw h hi s.1 s.2.1 p r).mpr
  have a₁ : M.mem m n → M.mem n l → M.mem m l := lt_trans h (max_nat hi hj r)
  have a₂ : M.mem a x → M.mem x i → M.mem a i := lt_trans h hi
  have a₃ : M.mem b y → M.mem y j → M.mem b j := lt_trans h hj
  grind

theorem compare {a b i j : M.obj} (ha : nat M a) (hb : nat M b) (hi : nat M i) (hj : nat M j) :
    before M i j a b ∨ (a = i ∧ b = j) ∨ before M a b i j := by
  obtain ⟨m,p⟩ := max_witness h ha hb
  obtain ⟨n,q⟩ := max_witness h hi hj
  rw [raw h hi ha hb p q,raw h ha hi hj q p]
  have cm := h.omega_ord.2.2 _ _ (max_nat ha hb p) (max_nat hi hj q)
  have ca := h.omega_ord.2.2 _ _ ha hi
  have cb := h.omega_ord.2.2 _ _ hb hj
  grind

theorem idx_ne {a b i j k : M.obj} (u : idx M a b k) (v : idx M i j k)
    (c : before M i j a b) : False := by
  obtain ⟨S,s⟩ := h.segment_exists a b
  obtain ⟨T,t⟩ := h.segment_exists i j
  have es := ((idx_segment h s).mp u).2.2.2
  have et := ((idx_segment h t).mp v).2.2.2
  refine finite_strict h u.2.2.1 ?_ ((t _).mpr ⟨a,b,rfl,c⟩) ?_ es et
  · intro z hz
    obtain ⟨x,y,rfl,r⟩ := (s z).mp hz
    exact (t _).mpr ⟨x,y,rfl,trans h v.1 v.2.1 r c⟩
  · intro hz
    obtain ⟨x,y,eq,r⟩ := (s _).mp hz
    obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
    exact irreflexive h u.1 u.2.1 r

theorem unique {a b i j k : M.obj} (u : idx M a b k) (v : idx M i j k) :
    a = i ∧ b = j := by
  rcases compare h u.1 u.2.1 v.1 v.2.1 with c|e|c
  · exact False.elim (idx_ne h u v c)
  · exact e
  · exact False.elim (idx_ne h v u c)
end Brief824.Address
