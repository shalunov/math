import Determined621
open IU16410
namespace IU621.Board
universe u
variable {M : Sets.{u}} [iu : IU611.ZF M] {b : Board M} {x y i f p a r n : M.obj}
local infixl:80 " ◃ " => IU611.get M

def Records (M : Sets.{u}) (p a n x : M.obj) : Prop :=
  ∀ j, M.mem j n → ∀ v, M.mem v M.omega → (M.mem (IU611.get M (IU611.get M p j) v) a ↔
    v = IU611.get M x j)

theorem recordsDef (p : M.obj) : D3 M (Records M p) := by
  intro C a n x u v w
  unfold Records
  apply Ctx.all
  refine Ctx.imp (Ctx.mem C.head (Ctx.lift v)) ?_
  apply Ctx.all
  have j := C.hd.up
  have k := C.next.hd
  exact Ctx.imp (Ctx.mem C.next.head (Ctx.const _ _)) (Ctx.iff
    ((((C.next.next.cn p).get j).get k).memV (Ctx.val u).up.up)
    (k.eqV ((Ctx.val w).up.up.get j)))

theorem Records.unique (ha : Records M p a n x) (hb : Records M p a n y)
    (hx : M.mem x b.B) (hn : M.mem n M.omega) : IU611.Agree M n x y := by
  intro j hj
  have v := IU611.natVal b.space hx ((from611 M).omegaTrans _ hn _ hj)
  exact (hb j hj _ v).mp ((ha j hj _ v).mpr rfl)

theorem bounded (hp : IU611.PairNat M p) (hx : M.mem x b.B) (hn : M.mem n M.omega) :
    ∃ k, M.mem k M.omega ∧ ∀ j, M.mem j n → M.mem (p ◃ j ◃ (x ◃ j)) k := by
  have h := from611 M
  let P := fun n => ∃ k, M.mem k M.omega ∧ ∀ j, M.mem j n → M.mem (p ◃ j ◃ (x ◃ j)) k
  have d : D1 M P := by
    intro C n v
    unfold P
    apply Ctx.ex
    refine Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) ?_
    apply Ctx.all
    have t := C.next.hd
    exact Ctx.imp (Ctx.mem C.next.head (Ctx.lift (Ctx.lift v)))
      ((((C.next.next.cn p).get t).get ((C.next.next.cn x).get t)).memV C.hd.up)
  apply h.induct d ⟨_,h.zero,fun _ e => (h.empty _ e).elim⟩ _ n hn
  rintro j hj ⟨k,hk,u⟩
  have he := hp.1 _ _ hj (IU611.natVal b.space hx hj)
  obtain ⟨m,hm,km,em⟩ := h.upper hk (h.next he)
  refine ⟨m,hm,?_⟩
  intro l hl
  rcases h.succMem.mp hl with e|rfl
  · exact km _ (u _ e)
  · exact em _ (h.succMem.mpr (.inr rfl))

theorem record (hp : IU611.PairNat M p) (ha : EClass M M.empty a)
    (hx : M.mem x b.B) (hn : M.mem n M.omega) :
    ∃ r, M.mem r a ∧ Records M p r n x := by
  have h := from611 M
  obtain ⟨k,hk,all⟩ := bounded hp hx hn
  let P := fun v => ∃ j, M.mem j n ∧ v = p ◃ j ◃ (x ◃ j)
  have d : D1 M P := by
    intro C v e
    unfold P
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      ((Ctx.val e).up.eqV (((C.next.cn p).get C.hd).get ((C.next.cn x).get C.hd)))
  obtain ⟨r,er⟩ := h.sep k d
  refine ⟨r,(ha _).mpr ⟨(h.power _ _).mpr
    (fun _ e => h.omegaTrans _ hk _ ((er _).mp e).1),k,hk,?_⟩,?_⟩
  · exact fun _ _ out => iff_of_false (h.empty _) (fun e => out ((er _).mp e).1)
  · intro j hj v hv
    refine ⟨?_,fun e => by rw [e]; exact (er _).mpr ⟨all _ hj,j,hj,rfl⟩⟩
    intro e
    obtain ⟨_,l,hl,eq⟩ := (er _).mp e
    have hw := h.omegaTrans _ hn _ hl
    obtain ⟨rfl,t⟩ := hp.2 _ _ _ _ (h.omegaTrans _ hn _ hj) hv hw (IU611.natVal b.space hx hw) eq
    exact t

theorem replaceAt (hx : M.mem x b.B) (hi : M.mem i M.omega) (ha : M.mem a M.omega) :
    ∃ y, M.mem y b.B ∧ IU611.Agree M i x y ∧ y ◃ i = a := by
  have h := from611 M
  let T := fun j v => (j = i ∧ v = a) ∨ (¬ j = i ∧ v = x ◃ j)
  have d : D2 M T := by
    intro C _ _ u v
    have e := Ctx.eq u (C.const i)
    exact Ctx.disj (Ctx.conj e (Ctx.eq v (C.const a)))
      (Ctx.conj (Ctx.neg e) ((Ctx.val v).eqV ((C.cn x).get (Ctx.val u))))
  obtain ⟨y,my,w⟩ := h.graph M.omega M.omega d (by
    intro j hj
    by_cases e : j = i
    · exact ⟨a,ha,.inl ⟨e,rfl⟩,fun _ _ v => (v.resolve_right (fun t => t.1 e)).2⟩
    · exact ⟨_,IU611.natVal b.space hx hj,.inr ⟨e,rfl⟩,
        fun _ _ v => (v.resolve_left (fun t => e t.1)).2⟩)
  refine ⟨y,(b.space _).mpr my,?_,(IU611.getMap my hi).trans
    ((w _ hi).resolve_right (fun t => t.1 rfl)).2⟩
  intro j hj
  have hw := h.omegaTrans _ hi _ hj
  exact ((IU611.getMap my hw).trans ((w _ hw).resolve_left (fun t =>
    h.irrefl i (t.1 ▸ hj))).2).symm

end IU621.Board
