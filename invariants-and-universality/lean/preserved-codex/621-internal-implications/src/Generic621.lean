import Response621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}}

theorem ZF.denseList (h : ZF M) {R : M.obj → M.obj → Prop} (d : D2 M R)
    (op : ∀ i z, M.mem i M.omega → R i z →
      ∃ n, M.mem n M.omega ∧ ∀ w, Near M z n w → R i w)
    (dense : ∀ i z n, M.mem i M.omega → M.mem z (Cantor M) → M.mem n M.omega →
      ∃ w, M.mem w (Cantor M) ∧ Near M z n w ∧ R i w) :
    ∃ t, DenseSequence M t ∧ ∀ z, Meets M t z → ∀ i, M.mem i M.omega → R i z := by
  let T := fun i u => ∀ z, M.mem z u ↔ M.mem z (Cantor M) ∧ R i z
  have dt : D2 M T := by
    intro C i u hi hu
    unfold T
    apply Ctx.all
    exact Ctx.iff (Ctx.mem C.head (Ctx.lift hu))
      (Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) (d _ _ _ (Ctx.lift hi) C.head))
  obtain ⟨t,mt,ev⟩ := h.graph M.omega (M.power (Cantor M)) dt (by
    intro i _
    obtain ⟨u,hu⟩ := h.sep (Cantor M) (P := R i) (fun C _ hz => d _ _ _ (C.const i) hz)
    exact ⟨u,(h.power _ _).mpr (fun _ e => ((hu _).mp e).1),hu,
      fun v _ hv => h.ext _ _ (fun z => (hv z).trans (hu z).symm)⟩)
  refine ⟨t,⟨mt,?_⟩,fun _ meet i hi => ((ev _ hi _).mp (meet i hi)).2⟩
  intro i hi
  refine ⟨(h.power _ _).mp (mt.2 _ hi).1,?_,?_⟩
  · intro z hz
    obtain ⟨m,hm,e⟩ := op i z hi ((ev _ hi z).mp hz).2
    exact ⟨m,hm,fun _ hw zw => (ev _ hi _).mpr ⟨hw,e _ zw⟩⟩
  · intro z hz n hn
    obtain ⟨w,hw,zw,r⟩ := dense i z n hi hz hn
    exact ⟨w,(ev _ hi _).mpr ⟨hw,r⟩,zw⟩

namespace Board
variable [iu : IU611.ZF M] {b : Board M} {A f z : M.obj} {first : Bool}
local infixl:80 " ◃ " => IU611.get M

theorem Strategy.generic (s : b.Strategy first A f) :
    ∃ t, DenseSequence M t ∧ ∀ z, Meets M t z → ∀ x i, M.mem x b.B → M.mem i M.omega →
      b.Good first f x i z := by
  have h := from611 M
  obtain ⟨p,hp⟩ := IU611.pairNatExists (M := M)
  obtain ⟨a,ha⟩ := h.hasEclass M.empty
  obtain ⟨l,r,ml,mr,onto⟩ := h.wordIndices ha
  let H := fun j x => M.mem x b.B ∧ Records M p (l ◃ j) (r ◃ j) x
  let R := fun j z => ∀ x, H j x → b.Good first f x (r ◃ j) z
  have d : D2 M R := by
    intro C j z v w
    unfold R H
    apply Ctx.all
    have k := (C.next.cn r).get (Ctx.val v).up
    exact Ctx.imp (Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (Ctx.tri (R := Records M p) (recordsDef p)
        ((C.next.cn l).get (Ctx.val v).up) k C.hd))
      (Ctx.tri (R := b.Good first f) (b.goodDef first f) C.hd k (Ctx.val w).up)
  have eq {j x w} (hj : M.mem j M.omega) (u : H j x)
      (g : b.Good first f x (r ◃ j) w) : R j w :=
    fun _ v => s.sameGood u.1 v.1 (IU611.getVal mr hj)
      (u.2.unique v.2 u.1 (IU611.getVal mr hj)) g
  have op (j z) (hj : M.mem j M.omega) (v : R j z) :
      ∃ n, M.mem n M.omega ∧ ∀ w, Near M z n w → R j w := by
    by_cases e : ∃ x, H j x
    · obtain ⟨x,u⟩ := e
      obtain ⟨n,hn,c⟩ := s.goodLocal u.1 (IU611.getVal mr hj) (v _ u)
      exact ⟨n,hn,fun _ zw => eq hj u (c _ zw)⟩
    · exact ⟨_,h.zero,fun _ _ x u => (e ⟨x,u⟩).elim⟩
  have dense (j z n) (hj : M.mem j M.omega) (hz : M.mem z (Cantor M)) (hn : M.mem n M.omega) :
      ∃ w, M.mem w (Cantor M) ∧ Near M z n w ∧ R j w := by
    by_cases e : ∃ x, H j x
    · obtain ⟨x,u⟩ := e
      obtain ⟨w,hw,zw,g⟩ := s.goodDense u.1 (IU611.getVal mr hj) hz hn
      exact ⟨w,hw,zw,eq hj u g⟩
    · exact ⟨z,hz,nearSelf _ _ _,fun x u => (e ⟨x,u⟩).elim⟩
  obtain ⟨t,dt,e⟩ := h.denseList d op dense
  refine ⟨t,dt,?_⟩
  intro z tz x i hx hi
  obtain ⟨u,hu,rec⟩ := record hp ha hx hi
  obtain ⟨j,hj,a',i'⟩ := onto _ _ hu hi
  have v := e _ tz _ hj x
  unfold H at v
  rw [IU611.getMap ml hj,IU611.getMap mr hj,a',i'] at v
  exact v ⟨hx,rec⟩

end Board
end IU621
