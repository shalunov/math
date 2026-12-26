import Binding621
import IU622Cardinal
open IU16410
namespace IU621.Recipient
universe u
set_option maxHeartbeats 1600000
variable {M : Sets.{u}} [iu : IU611.ZF M] {F P R k E C r p t a b : M.obj}
  {mode : IU622.Mode}

theorem cutUnion (k E P : M.obj) (me : M.Map E k (M.power (box M (Cantor M) (Cantor M)))) :
    ∃ R, RestrictedUnion M k E P R := by
  have h := from611 M
  obtain ⟨p,hp⟩ := h.product P P
  let D := fun t => ∃ i, M.mem i k ∧ M.mem t (IU611.get M E i)
  have d : D1 M D := by
    intro X _ v
    unfold D
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem X.head (Ctx.const _ _))
      ((Ctx.val v).up.memV ((X.next.cn E).get X.hd))
  obtain ⟨R,e⟩ := h.sep p d
  refine ⟨R,fun _ t => (hp _).mp ((e _).mp t).1,?_⟩
  intro x y
  constructor
  · intro w
    obtain ⟨u,i,hi,v⟩ := (e _).mp w
    rw [IU611.getMap me hi] at v
    exact ⟨((hp.pair h).mp u).1,((hp.pair h).mp u).2,i,hi,v⟩
  · rintro ⟨hx,hy,i,hi,v⟩
    exact (e _).mpr ⟨(hp.pair h).mpr ⟨hx,hy⟩,i,hi,by rw [IU611.getMap me hi]; exact v⟩

theorem pullSequence (L : IU622.Data M mode) (mr : M.Map r (Cantor M) L.C) :
    ∃ E, M.Map E L.κ (M.power (box M (Cantor M) (Cantor M))) ∧
      ∀ i, M.mem i L.κ → ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
        (M.atPair (M.app E i) x y ↔ M.atPair (M.app L.E i) (M.app r x) (M.app r y)) := by
  have h := from611 M
  let D := fun i x y => M.atPair (IU611.get M L.E i) (IU611.get M r x) (IU611.get M r y)
  have dd : D3 M D := by
    intro X _ _ _ hi hx hy
    exact Ctx.tri (R := M.atPair) (fun _ _ _ _ => Ctx.edge h)
      ((X.cn _).get (Ctx.val hi)) ((X.cn _).get (Ctx.val hx)) ((X.cn _).get (Ctx.val hy))
  obtain ⟨E,me,ev⟩ := h.relations L.κ (Cantor M) dd
  refine ⟨E,me,?_⟩
  intro i hi x y hx hy
  rw [ev _ hi _ _ hx hy]
  unfold D
  rw [IU611.getMap L.relations hi,IU611.getMap mr hx,IU611.getMap mr hy]

theorem singleCopy (L : IU622.Data M mode) (ad : IU611.AD M)
    (mr : M.Map r (Cantor M) L.C) (ri : M.InjOn r (Cantor M)) (pp : Perfect M P) :
    ∃ j, M.Map j (Cantor M) P ∧ ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) → x ≠ y →
      ∀ i, M.mem i L.κ → ¬ M.atPair (M.app L.E i) (M.app r (M.app j x)) (M.app r (M.app j y)) := by
  have h := from611 M
  have c := categoryAD ad
  obtain ⟨E,me,e⟩ := pullSequence L mr
  obtain ⟨R,un⟩ := cutUnion L.κ E P me
  have thin (i) (hi : M.mem i L.κ) : Thin M P (M.app E i) := by
    apply h.thinSections c.myc pp (c.bp _ _ pp)
    intro x hx
    let T := M.atPair (M.app L.E i) (M.app r x)
    obtain ⟨b,eb⟩ := h.sep L.C (P := T)
      (fun X _ v => Ctx.edge h (X.const _) (X.const _) v)
    have ct := L.small i _ b hi (mr.2 _ (pp.1 _ hx)).1 ⟨_,(L.relations.2 _ hi).2,eb⟩
    obtain ⟨a,ea⟩ := h.makeClass (M.app E i) x
    have sub (z) (hz : M.mem z a) := ((ea z).mp hz).1
    have sm : M.AtMost a b := by
      obtain ⟨f,mf,ev⟩ := h.graph a b (R := M.atPair r)
        (fun X _ _ u v => Ctx.edge h (X.const _) u v) (by
          intro y hy
          have w := (e _ hi _ _ (pp.1 _ hx) (sub _ hy)).mp ((ea _).mp hy).2
          exact ⟨_,(eb _).mpr ⟨(mr.2 _ (sub _ hy)).1,w⟩,(mr.2 _ (sub _ hy)).2,
            fun _ _ t => (h.map_eval mr t).2.symm⟩)
      exact ⟨f,mf,fun x y u v t => ri x y (sub _ u) (sub _ v)
        ((h.map_eval mr (ev _ u)).2.trans (t.trans (h.map_eval mr (ev _ v)).2.symm))⟩
    exact ⟨a,h.trans sm ct,fun _ hy g => (ea _).mpr ⟨pp.1 _ hy,g⟩⟩
  obtain ⟨F,cf,cover⟩ := c.union _ _ _ _ L.rows me pp un thin
  obtain ⟨z,hz⟩ := pp.2.1
  obtain ⟨_,j,_,_,cj,_,apart⟩ := c.myc _ _ pp cf z z M.empty hz hz h.zero
  refine ⟨j,cj.1,?_⟩
  intro x y hx hy ne i hi u
  have a := (cj.1.2 _ hx).1
  have b := (cj.1.2 _ hy).1
  obtain ⟨l,hl,t⟩ := cover _ _ a b ((un.2 _ _).mpr ⟨a,b,i,hi,
    (e _ hi _ _ (pp.1 _ a) (pp.1 _ b)).mpr u⟩)
  exact apart _ _ hx hy ne l hl t

end IU621.Recipient
