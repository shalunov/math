import FiniteLevel824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
include h
theorem all_levels_finite : ∀ n, nat M n → ∃ T, levelWords M n T ∧ finite M T := by
  let v := push M.omega fun _ => M.two
  refine h.omega_induction _ (someQ (both (.all (equiv (.mem 0 1) (mapGraph 0 2 4)))
    (finiteF 2 0))) v ?_ ?_ ?_
  · intro i
    have e := fun T => finite_ok h (push T (push i v)) 2 0 rfl
    simp only [some_ok,both_ok,all_ok,equiv_ok,mem_ok,mapGraph_ok h,push,e,v,levelWords]
  · obtain ⟨T,t,r⟩ := insert_finite h (finite_empty h) M.empty
    refine ⟨T,?_,t⟩
    intro s
    rw [r]
    have e : M.Map M.empty M.empty M.two :=
      ⟨fun x m => False.elim (h.empty_spec x m),fun x m => False.elim (h.empty_spec x m)⟩
    exact ⟨fun u => (u.resolve_left (h.empty_spec _)).symm ▸ e,
      fun u => .inr (h.graph_ext u e (fun _ m => False.elim (h.empty_spec _ m)))⟩
  · rintro n nn ⟨S,s,f⟩
    obtain ⟨T,t⟩ := level_exists h (h.succ_nat nn)
    exact ⟨T,t,child_level h nn s t f⟩

theorem half_missing {n D J : M.obj} (nn : nat M n) (j : packs M M.one n D J) :
    ∃ t, M.Map t n M.two ∧ ¬ M.mem t D := by
  apply Classical.byContradiction
  intro no
  have all (x) (e : M.Map x n M.two) : M.mem x D :=
    Classical.byContradiction fun a => no ⟨x,e,a⟩
  obtain ⟨H,l,k,nk,g,m,i,o⟩ := all_levels_finite h n nn
  obtain ⟨x,rx,b⟩ := h.characteristic .bot (fun _ => M.empty)
  obtain ⟨y,ry,w⟩ := h.characteristic (.eq 0 0) (fun _ => M.empty)
  obtain ⟨t,a,_⟩ := Game.initial h rx ⟨n,nn⟩
  obtain ⟨u,u',r⟩ := Game.initial h rx (one h)
  obtain ⟨v,v',s⟩ := Game.initial h ry (one h)
  have ne : u ≠ v := by
    intro e
    have z : M.mem M.empty M.one := (h.succ_iff ..).mpr (.inl rfl)
    have eq := (r _ z).trans ((congrArg (fun j => M.app j M.empty) e).trans (s _ z).symm)
    exact (b _ h.zero_nat).mp (eq.trans ((w _ h.zero_nat).mpr rfl))
  let p := someQ (someQ (both (ord 2 1 0) (someQ (both (cell 4 1 0)
    (either (both (.eq 2 5) (jobF 6 7 8 0))
      (someQ (both (cell 5 3 0) (jobF 7 0 10 1))))))))
  let d := push g (push k (push J (push t (push v fun _ => u))))
  obtain ⟨G,hG⟩ := h.separation p d (M.power (M.power M.omega))
  have e (a' c) (na : nat M a') (ck : M.mem c k) :
      M.atPair G a' c ↔ (a' = k ∧ job M J t v (M.app g c)) ∨
        ∃ t', M.atPair g a' t' ∧ job M J t' u (M.app g c) := by
    rw [Sets.atPair,hG,and_iff_right (h.ordered_in na (h.lt_nat nk ck))]
    simp only [p,some_ok,both_ok,ord_ok _ h,cell_ok _ h,eq_ok,either_ok,job_ok h,push,d]
    constructor
    · rintro ⟨_,_,q,_,z,f⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj q
      rw [(h.fmap m z).2]
      exact f
    · exact fun f => ⟨a',c,rfl,_,(m.2 _ ck).2,f⟩
  apply Address.pigeon h k nk G
  intro r' h'
  have n' := h.lt_nat (h.succ_nat nk) ((h.succ_iff ..).mpr h')
  have old (c) (ck : M.mem c k) := all _ ((l _).mp (m.2 _ ck).1)
  rcases h' with rfl|b'
  · obtain ⟨z,tz,j'⟩ := j.1 _ (all _ a) _ v'
    obtain ⟨c,ck,q⟩ := o z ((l _).mpr tz)
    subst z
    refine ⟨c,ck,(e _ _ nk ck).mpr (.inl ⟨rfl,j'⟩),?_⟩
    intro i' ni s'
    rcases (e _ _ (h.lt_nat (h.succ_nat nk) ((h.succ_iff ..).mpr ni)) ck).mp s' with p'|⟨_,d',l'⟩
    · exact p'.1
    obtain ⟨ik,rfl⟩ := h.fmap m d'
    exact False.elim (ne (j.2 _ _ _ _ _ (old _ ik) (all _ a) u' v' tz l' j').2)
  · obtain ⟨z,tz,j'⟩ := j.1 _ (old _ b') _ u'
    obtain ⟨c,ck,q⟩ := o z ((l _).mpr tz)
    subst z
    refine ⟨c,ck,(e _ _ n' ck).mpr (.inr ⟨_,(m.2 _ b').2,j'⟩),?_⟩
    intro i' ni s'
    rcases (e _ _ (h.lt_nat (h.succ_nat nk) ((h.succ_iff ..).mpr ni)) ck).mp s' with ⟨_,l'⟩|⟨_,d',l'⟩
    · exact False.elim (ne (j.2 _ _ _ _ _ (old _ b') (all _ a) u' v' tz j' l').2)
    obtain ⟨ik,rfl⟩ := h.fmap m d'
    exact i _ _ ik b' (j.2 _ _ _ _ _ (old _ ik) (old _ b') u' u' tz l' j').1
end Brief824.Degree
