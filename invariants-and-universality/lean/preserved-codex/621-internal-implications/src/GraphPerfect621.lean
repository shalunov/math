import GraphRows621
open IU16410 IU823FO IU622F
namespace IU621.Recipient
universe u
set_option maxHeartbeats 1600000
variable {B : Model.{u}} [iu : IU611.ZF (native B)] {P T r g C : B.obj}
  {mode : IU622.Mode}

omit iu in
theorem supportAgree (h : ZF (native B)) {x y a b n : B.obj}
    (mx : (native B).Map x B.omega B.two) (my : (native B).Map y B.omega B.two)
    (ex : Support (native B) x a) (ey : Support (native B) y b) (hn : B.mem n B.omega) :
    IU622.Agree (native B) x y n ↔ Near (native B) a n b := by
  constructor
  · intro t i hi
    have v := h.omegaTrans _ hn _ hi
    exact (ex.agree ey h mx my v).mp
      (h.map_eval my ((t _ hi _).mp (mx.2 _ v).2)).2.symm
  · intro t i hi k
    have v := h.omegaTrans _ hn _ hi
    have e := (ex.agree ey h mx my v).mpr (t _ hi)
    rw [h.edge_iff mx,h.edge_iff my,e]

theorem graphPerfect (hc : CantorDomain B C) (pp : IU622F.Perfect B C P)
    (mr : (native B).Map r (Cantor (native B)) C)
    (ro : (native B).Onto r (Cantor (native B)) C)
    (sr : ∀ a, B.mem a (Cantor (native B)) → Support (native B) (read B r a) a) :
    ∃ T, Perfect (native B) T ∧ ∀ a, B.mem a T → B.mem (read B r a) P := by
  have h := from611 (native B)
  obtain ⟨T,e⟩ := h.sep (Cantor (native B)) (P := fun a => B.mem (IU611.get (native B) r a) P)
    (fun X _ u => (((X.cn r).get (Ctx.val u)).memV (X.cn P)))
  have mem (a) : B.mem a T ↔ B.mem a (Cantor (native B)) ∧ B.mem (read B r a) P := by
    apply (e _).trans
    apply and_congr_right
    intro ha
    rw [IU611.getMap mr ha]
  have liftP (x) (hx : B.mem x P) : ∃ a, B.mem a T ∧ read B r a = x := by
    obtain ⟨a,ha,ea⟩ := ro _ (pp.1 _ hx)
    exact ⟨a,(mem _).mpr ⟨ha,by change B.mem ((native B).app r a) P; rw [ea]; exact hx⟩,ea⟩
  have eq {a b n} (ha : B.mem a (Cantor (native B))) (hb : B.mem b (Cantor (native B)))
      (hn : B.mem n B.omega) :=
    supportAgree h ((hc _).mp (mr.2 _ ha).1) ((hc _).mp (mr.2 _ hb).1) (sr _ ha) (sr _ hb) hn
  obtain ⟨x,hx⟩ := pp.2.1
  obtain ⟨a,ha,_⟩ := liftP x hx
  refine ⟨T,⟨fun _ hy => ((mem _).mp hy).1,⟨a,ha⟩,?_,?_⟩,fun _ hy => ((mem _).mp hy).2⟩
  · intro y hy v
    apply (mem _).mpr
    refine ⟨hy,pp.2.2.1 _ (mr.2 _ hy).1 ?_⟩
    intro n
    obtain ⟨z,hz,yz⟩ := v n.v n.ok
    obtain ⟨u,w⟩ := (mem _).mp hz
    exact ⟨_,w,(eq hy u n.ok).mpr yz⟩
  · intro y hy n hn
    obtain ⟨u,w⟩ := (mem _).mp hy
    obtain ⟨z,hz,ne,t⟩ := pp.2.2.2 _ w ⟨n,hn⟩
    obtain ⟨b,hb,rfl⟩ := liftP z hz
    exact ⟨b,hb,(eq u ((mem _).mp hb).1 hn).mp t,fun v => ne (congrArg (read B r) v.symm)⟩

theorem graphCopy (L : IU622.Data (native B) mode) (ad : IU611.AD (native B))
    (pp : IU622F.Perfect B L.C P) :
    ∃ j, (native B).Map j L.C P ∧ ∀ x y, B.mem x L.C → B.mem y L.C → x ≠ y →
      ∀ i, B.mem i L.κ →
        ¬ B.atPair (read B L.E i) (read B j x) (read B j y) := by
  have h := from611 (native B)
  obtain ⟨g,mg,gi,go,s,_⟩ := h.binaryBridge (c := L.C) L.cantor
  obtain ⟨r,mr,e⟩ := h.graph (Cantor (native B)) L.C (R := fun a x => B.atPair g x a)
    (fun X _ _ v u => Ctx.edge h (X.const _) u v) (by
      intro a ha
      obtain ⟨x,hx,w⟩ := go _ ha
      exact ⟨x,hx,(h.edge_iff mg _ _).mpr ⟨hx,w⟩,fun _ hy t => gi _ _ hy hx
        ((h.map_eval mg t).2.trans w.symm)⟩)
  have right (a) (ha : B.mem a (Cantor (native B))) := (h.map_eval mg (e _ ha)).2
  have ri : (native B).InjOn r (Cantor (native B)) :=
    fun _ _ ha hb w => (right _ ha).symm.trans
      ((congrArg ((native B).app g) w).trans (right _ hb))
  have ro : (native B).Onto r (Cantor (native B)) L.C :=
    fun _ hx => ⟨_,(mg.2 _ hx).1,gi _ _ (mr.2 _ (mg.2 _ hx).1).1 hx (right _ (mg.2 _ hx).1)⟩
  obtain ⟨T,pt,sub⟩ := graphPerfect L.cantor pp mr ro (by
    intro a ha
    have v := s _ (mr.2 _ ha).1
    rw [right _ ha] at v
    exact v)
  obtain ⟨j,mj,w⟩ := singleCopy L ad mr ri pt
  obtain ⟨l,ml,el⟩ := h.comp mg mj
  have l' : (native B).Map l L.C (Cantor (native B)) := IU622.enlarge ml pt.1
  obtain ⟨v,mv,ev⟩ := h.comp l' mr
  have map : (native B).Map v L.C P := by
    refine ⟨mv.1,fun x hx => ⟨?_,(mv.2 _ hx).2⟩⟩
    rw [ev _ hx]
    exact sub _ (ml.2 _ hx).1
  refine ⟨v,map,?_⟩
  intro x y hx hy ne i hi
  change ¬ B.atPair (read B L.E i) ((native B).app v x) ((native B).app v y)
  rw [ev _ hx,ev _ hy,el _ hx,el _ hy]
  exact w _ _ (mg.2 _ hx).1 (mg.2 _ hy).1 (fun t => ne (gi _ _ hx hy t)) i hi
end IU621.Recipient
