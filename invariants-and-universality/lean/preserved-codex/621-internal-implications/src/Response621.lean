import History621
open IU16410
namespace IU621.Board
universe u
variable {M : Sets.{u}} [iu : IU611.ZF M] {b : Board M} {x y z A i f n : M.obj}
  {first : Bool}
local infixl:80 " ◃ " => IU611.get M

def Longer (b : Board M) (first : Bool) (f x i z y : M.obj) : Prop :=
  M.mem y b.B ∧ IU611.Agree M i x y ∧ M.mem i (b.N ◃ (y ◃ i)) ∧
    b.Safe first f y (M.succ i) z

def Good (b : Board M) (first : Bool) (f x i z : M.obj) : Prop :=
  b.Safe first f x i z → ∃ y, b.Longer first f x i z y

theorem agreesDef (M : Sets.{u}) [iu : IU611.ZF M] : D3 M (IU611.Agree M) := by
  intro C _ _ _ u v w
  unfold IU611.Agree
  apply Ctx.all
  exact Ctx.imp (Ctx.mem C.head (Ctx.lift u))
    (((Ctx.val v).up.get C.hd).eqV ((Ctx.val w).up.get C.hd))

theorem longerDef (b : Board M) (first : Bool) (f : M.obj) {C : Ctx M}
    {x i z y : C.env → M.obj} (u : C.Value x) (v : C.Value i) (w : C.Value z) (r : C.Value y) :
    C.Pred (fun t => b.Longer first f (x t) (i t) (z t) (y t)) :=
  Ctx.conj (r.memV (C.cn b.B))
    (Ctx.conj (Ctx.tri (R := IU611.Agree M) (agreesDef M) v u r)
      (Ctx.conj (v.memV ((C.cn b.N).get (r.get v)))
        (Ctx.tri (R := b.Safe first f) (b.safeDef first f) r (v.suc (from611 M)) w)))

theorem goodDef (b : Board M) (first : Bool) (f : M.obj) : D3 M (b.Good first f) := by
  intro C x i z u v w
  unfold Good
  refine Ctx.imp (b.safeDef first f _ _ _ _ u v w) ?_
  apply Ctx.ex
  exact b.longerDef first f (Ctx.val u).up (Ctx.val v).up (Ctx.val w).up C.hd

theorem Strategy.sameGood (s : b.Strategy first A f) (hx : M.mem x b.B) (hy : M.mem y b.B)
    (hi : M.mem i M.omega) (a : IU611.Agree M i x y) (p : b.Good first f x i z) :
    b.Good first f y i z := by
  intro h
  obtain ⟨v,hv,e,k,t⟩ := p (s.move hy hx hi (fun j hj => (a j hj).symm) h)
  exact ⟨v,hv,fun j hj => (a j hj).symm.trans (e j hj),k,t⟩

theorem Strategy.safeLocal (s : b.Strategy first A f) (hx : M.mem x b.B)
    (hi : M.mem i M.omega) :
    ∃ m, M.mem m M.omega ∧ ∀ z w, Near M z m w →
      (b.Safe first f x i z ↔ b.Safe first f x i w) := by
  have h := from611 M
  have he : M.mem (front M first i) M.omega := by
    cases first
    · exact hi
    · exact h.next hi
  obtain ⟨k,hk,r⟩ := b.playsLocal hx hi
  obtain ⟨l,hl,u⟩ := b.playsLocal (IU611.getVal s.map hx) he
  obtain ⟨m,hm,km,lm⟩ := h.upper hk hl
  exact ⟨m,hm,fun _ _ zw => and_congr (r _ _ (zw.cut km)) (u _ _ (zw.cut lm))⟩

theorem Strategy.goodLocal (s : b.Strategy first A f) (hx : M.mem x b.B)
    (hi : M.mem i M.omega) (p : b.Good first f x i z) :
    ∃ m, M.mem m M.omega ∧ ∀ w, Near M z m w → b.Good first f x i w := by
  by_cases a : b.Safe first f x i z
  · obtain ⟨y,hy,u,v,d⟩ := p a
    obtain ⟨m,hm,e⟩ := s.safeLocal hy ((from611 M).next hi)
    exact ⟨m,hm,fun _ zw _ => ⟨y,hy,u,v,(e _ _ zw).mp d⟩⟩
  · obtain ⟨m,hm,e⟩ := s.safeLocal hx hi
    exact ⟨m,hm,fun _ zw g => (a ((e _ _ zw).mpr g)).elim⟩

theorem Strategy.goodDense (s : b.Strategy first A f) (hx : M.mem x b.B)
    (hi : M.mem i M.omega) (hz : M.mem z (Cantor M)) (hn : M.mem n M.omega) :
    ∃ w, M.mem w (Cantor M) ∧ Near M z n w ∧ b.Good first f x i w := by
  have h := from611 M
  by_cases safe : b.Safe first f x i z
  · obtain ⟨m,hm,nm,im⟩ := h.upper hn (h.next hi)
    obtain ⟨a,ha,za,len⟩ := b.onto z m hm
    obtain ⟨y,hy,xy,ey⟩ := replaceAt hx hi ha
    have e := s.move hx hy hi xy safe
    have en : b.N ◃ (y ◃ i) = m := by rw [ey,IU611.getMap b.lengths ha,len]
    have t : b.Plays y (M.succ i) z := by
      apply e.1.add h
      rw [en,ey,IU611.getMap b.labels ha]
      exact za.rev
    obtain ⟨w,hw,v⟩ := s.active _ _ hy hi ⟨z,hz,t,e.2⟩
    have near := v.1 i (h.succMem.mpr (.inr rfl))
    rw [en,ey,IU611.getMap b.labels ha] at near
    refine ⟨w,hw,(za.chain near).cut nm,fun _ => ⟨y,hy,xy,?_,v⟩⟩
    rw [en]
    exact im _ (h.succMem.mpr (.inr rfl))
  · exact ⟨z,hz,nearSelf _ _ _,fun t => (safe t).elim⟩

end IU621.Board
