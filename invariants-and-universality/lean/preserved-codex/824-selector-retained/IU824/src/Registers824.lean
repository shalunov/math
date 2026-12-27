import Code824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}

namespace ZF
variable (h : ZF M)
include h

theorem zero_nat : nat M M.empty := h.infinity.1.1
theorem succ_nat {x : M.obj} (hx : nat M x) : nat M (M.succ x) := h.infinity.1.2 _ hx
theorem lt_nat {x y : M.obj} (hx : nat M x) (hy : M.mem y x) : nat M y :=
  h.omega_ord.1 _ hx _ hy
theorem zero_le {x : M.obj} (hx : nat M x) : M.mem M.empty (M.succ x) := by
  apply (h.succ_iff ..).mpr
  rcases h.omega_ord.2.2 _ _ h.zero_nat hx with e | e | e
  · exact .inl e
  · exact .inr e
  · exact False.elim (h.empty_spec _ e)
theorem step_le {i x : M.obj} (hx : nat M x) (hi : nat M i) :
    M.mem (M.succ i) (M.succ x) ↔ M.mem i x := by
  have si := h.succ_nat hi
  constructor
  · intro e
    have t := (h.succ_iff i i).mpr (.inl rfl)
    rcases (h.succ_iff ..).mp e with eq | p
    · rw [← eq]
      exact t
    · exact (downward h.omega_ord hx).1 _ p _ t
  intro ix
  apply (h.succ_iff ..).mpr
  rcases h.omega_ord.2.2 _ _ si hx with e | e | e
  · exact .inl e
  · exact .inr e
  · rcases (h.succ_iff ..).mp e with eq | v
    · subst x
      exact False.elim (h.no_loop i ix)
    · exact False.elim (h.no_loop i ((downward h.omega_ord hi).1 _ v _ ix))

end ZF
def vectors (M : Sets.{u}) := M.power (M.power (M.power M.omega))
def regVec (M : Sets.{u}) (f : M.obj) := M.Map f M.omega M.omega

namespace Inner
variable (j : Inner N M)
open Syntax

theorem regVec_iff (f : N.obj) : regVec M (j.i f) ↔ regVec N f := by
  unfold regVec
  rw [← j.omega,j.map_iff]

theorem vec_mem {f : N.obj} (hf : regVec N f) : M.mem (j.i f) (j.i (vectors N)) := by
  apply (j.mem ..).mpr
  apply (j.inside.power_spec ..).mpr
  intro t ht
  obtain ⟨a,b,ha,hb,rfl⟩ := ZF.range_of_map hf ht
  exact j.inside.ordered_in ha hb

/-- Construct one updated register state in the inner model. The old vector
is allowed to be absent at initialization, in which case the tail is zero. -/
theorem update {f a : M.obj} (hf : regVec M f) (ha : nat M a) (g : N.obj)
    (hg : ∀ k y, nat M k → k ≠ a → (M.atPair (j.i g) k y ↔ M.app f k = y)) :
    M.mem f (j.i (vectors N)) := by
  obtain ⟨x,hx,rfl⟩ := j.nat_back ha
  obtain ⟨b,_,hb⟩ := j.nat_back (hf.2 _ ha).1
  let q := someQ (someQ (both (ord 2 1 0) (both (.mem 1 3) (either
    (both (.eq 1 4) (.eq 0 5)) (both (neg (.eq 1 4)) (cell 6 1 0))))))
  let s := push N.omega (push x (push b fun _ => g))
  obtain ⟨u,hu⟩ := j.inside.separation q s (N.power (N.power N.omega))
  have spec : ∀ t, q.holds N.mem (push t s) ↔ ∃ k y, t = N.ordered k y ∧
      nat N k ∧ ((k = x ∧ y = b) ∨ (k ≠ x ∧ N.atPair g k y)) := by
    intro t
    simp only [s,q,some_ok,both_ok,ord_ok _ j.inside,mem_ok,either_ok,eq_ok,neg_ok,
      cell_ok _ j.inside,push,nat,Ne]
  have equal : j.i u = f := by
    apply j.outside.ext
    intro t
    constructor
    · intro ht
      obtain ⟨p,hp,rfl⟩ := j.unpack ht
      obtain ⟨k,y,rfl,hk,alt⟩ := (spec p).mp ((hu p).mp hp).2
      rw [j.ordered]
      have nk := (j.nat_iff _).mpr hk
      have eq : M.app f (j.i k) = j.i y := by
        rcases alt with ⟨rfl,rfl⟩ | ⟨ne,e⟩
        · exact hb.symm
        · exact (hg _ _ nk (fun eq => ne (j.inj eq))).mp ((j.at_pair ..).mpr e)
      rw [← eq]
      exact (hf.2 _ nk).2
    · intro ht
      obtain ⟨k,hk,rfl⟩ := hf.1 _ ht
      obtain ⟨c,hc,rfl⟩ := j.nat_back hk
      obtain ⟨y,hy,eq⟩ := j.nat_back (hf.2 _ hk).1
      rw [← eq,← j.ordered,j.mem,hu,spec]
      refine ⟨j.inside.ordered_in hc hy,c,y,rfl,hc,?_⟩
      by_cases e : c = x
      · subst c
        exact .inl ⟨rfl,j.inj (eq.trans hb.symm)⟩
      · exact .inr ⟨e,(j.at_pair ..).mp ((hg _ _ hk (fun z => e (j.inj z))).mpr eq.symm)⟩
  have mem := j.vec_mem ((j.regVec_iff u).mp (equal.symm ▸ hf))
  exact equal ▸ mem

theorem init {f : M.obj} (hf : regVec M f)
    (tail : ∀ a, nat M a → a ≠ M.empty → M.app f a = M.empty) :
    M.mem f (j.i (vectors N)) := by
  obtain ⟨g,hg⟩ := j.inside.replacement (ord 0 1 2) (fun _ => N.empty) N.omega (by
    intro x _
    simp only [ord_ok _ j.inside,push]
    exact ⟨_,rfl,fun _ e => e⟩)
  have graph : ∀ k y, nat M k → (M.atPair (j.i g) k y ↔ M.empty = y) := by
    intro k y hk
    obtain ⟨x,hx,rfl⟩ := j.nat_back hk
    constructor
    · intro e
      obtain ⟨b,hb,rfl⟩ := j.unpair e
      obtain ⟨a,_,eq⟩ := (hg _).mp hb
      rw [ord_ok _ j.inside] at eq
      have eb : b = N.empty := (j.inside.ordered_inj eq).2
      rw [eb,j.empty]
    · rintro rfl
      rw [← j.empty,j.at_pair]
      exact (hg _).mpr ⟨x,hx,(ord_ok _ j.inside ..).mpr rfl⟩
  refine j.update hf j.outside.zero_nat g ?_
  intro k y hk ne
  rw [tail _ hk ne,graph _ _ hk]

theorem after_step {y op reg yes no i s k t l : M.obj}
    (hs : M.mem s (j.i (vectors N))) (ms : regVec M s) (mt : regVec M t)
    (regm : M.Map reg l M.omega) (il : M.mem i l) (st : step M y op reg yes no i s k t) :
    M.mem t (j.i (vectors N)) := by
  obtain ⟨g,rfl⟩ := j.back _ _ hs
  refine j.update mt (regm.2 _ il).1 g ?_
  intro a b ha ne
  rw [st.1 a ha ne]
  constructor
  · exact fun p => (j.outside.fmap ms p).2
  · rintro rfl
    exact (ms.2 a ha).2

theorem history {R h B : M.obj} (hn : nat M h) (hr : M.Map R (M.succ h) B)
    (start : M.mem (M.app R M.empty) (j.i (vectors N)))
    (next : ∀ i, M.mem i h → M.mem (M.app R i) (j.i (vectors N)) →
      M.mem (M.app R (M.succ i)) (j.i (vectors N))) :
    ∃ r, j.i r = R ∧ M.Map R (M.succ h) (j.i (vectors N)) := by
  let P := fun k => M.mem k (M.succ h) → M.mem (M.app R k) (j.i (vectors N))
  have p : ∀ k, nat M k → P k := by
    refine j.outside.omega_induction P
      (.imp (.mem 0 1) (someQ (both (cell 3 1 0) (.mem 0 4))))
      (push (M.succ h) (push R fun _ => j.i (vectors N))) ?_ (fun _ => start) ?_
    · intro k
      simp only [imp_ok,mem_ok,some_ok,both_ok,cell_ok _ j.outside,push]
      unfold P
      apply imp_congr_right
      intro hk
      constructor
      · rintro ⟨v,hv,hv'⟩
        rw [(j.outside.fmap hr hv).2]
        exact hv'
      · exact fun e => ⟨_,(hr.2 _ hk).2,e⟩
    · intro k hk ih le
      have kh := (j.outside.step_le hn hk).mp le
      exact next _ kh (ih ((j.outside.succ_iff ..).mpr (.inr kh)))
  have hr' : M.Map R (M.succ h) (j.i (vectors N)) :=
    ⟨hr.1,fun k hk => ⟨p k (j.outside.lt_nat (j.outside.succ_nat hn) hk) hk,(hr.2 k hk).2⟩⟩
  obtain ⟨r,eq⟩ := j.finite_graph (j.outside.succ_nat hn) hr'
  exact ⟨r,eq,hr'⟩
end Inner
end Brief824
