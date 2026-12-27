import IU8101Pull
import IU8111Graph

/-! The input relation is Borel on the original square, with its original
metric topology. The two streams need not be the same or independent. -/
open IU16410 IU823FO IU8111
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {C : Chart M} {f g : M.obj → M.obj} {Y d c R : M.obj}
set_option maxHeartbeats 2100000
set_option maxRecDepth 4800

abbrev Pt (M : Model.{u}) (Y : M.obj) := {x : M.obj // M.mem x Y}

def metricSquare (M : Model.{u}) (Y d : M.obj) : Chart M where
  X := Pt M Y × Pt M Y
  addr := fun x => M.ordered x.1.val x.2.val
  box := M.power (M.power Y)
  bound := fun x => IU821FO.pair_bound x.1.property x.2.property
  near := fun x y n => Close M d n x.1.val y.1.val ∧ Close M d n x.2.val y.2.val

def BoxIn (M : Model.{u}) (Y d c E : M.obj) (k : N M) :=
  ∀ x y, M.mem x Y → M.mem y Y →
    Close M d (lo k) x (read M c (lo (hi k)).v) →
    Close M d (lo k) y (read M c (hi (hi k)).v) →
    M.atPair E x y

def ReadOpen (M : Model.{u}) (Y d c E r s : M.obj) :=
  ∃ k : N M, BoxIn M Y d c E k ∧
    M.mem (cp (lo k) (lo (hi k))).v r ∧ M.mem (cp (lo k) (hi (hi k))).v s

theorem read_open_test (u : Stream C f) (v : Stream C g) (Y d c E : M.obj) :
    Test C (fun z => ReadOpen M Y d c E (f z) (g z)) := by
  unfold ReadOpen
  apply test_ex
  · intro Γ A i z h w
    apply D.and
    · unfold BoxIn Close Sets.atPair
      fd
    exact ((h.lo.cp h.hi.lo).v.mem (u.defn w)).and
      ((h.lo.cp h.hi.hi).v.mem (v.defn w))
  exact fun i => (test_const C _).and ((u.bits _).and (v.bits _))

theorem read_open_iff (p : Polish M Y d c R) {E x y : M.obj}
    (o : (metricSquare M Y d).IsOpen ((metricSquare M Y d).test E))
    (hx : M.mem x Y) (hy : M.mem y Y) :
    ReadOpen M Y d c E (code M d c x) (code M d c y) ↔ M.atPair E x y := by
  constructor
  · rintro ⟨k,b,a,h⟩
    exact b _ _ hx hy ((code_bit _ _ _ _ _ _).mp a) ((code_bit _ _ _ _ _ _).mp h)
  intro h
  obtain ⟨n,t⟩ := o (⟨x,hx⟩,⟨y,hy⟩) h
  obtain ⟨i,u⟩ := p.dense.2.2.1 x hx (S n)
  obtain ⟨j,v⟩ := p.dense.2.2.1 y hy (S n)
  refine ⟨cp (S n) (cp i j),?_⟩
  simp only [BoxIn,lo_cp,hi_cp,code_bit]
  refine ⟨fun a b ha hb r s => t (⟨a,ha⟩,⟨b,hb⟩) ?_,u,v⟩
  exact ⟨p.dense.2.2.2.2 _ _ _ _ hx ha (p.dense.2.1 _) u r,
    p.dense.2.2.2.2 _ _ _ _ hy hb (p.dense.2.1 _) v s⟩

def OpenIn (M : Model.{u}) (Y d U : M.obj) :=
  ∀ x, M.mem x Y → M.mem x U →
    ∃ n : N M, ∀ y, M.mem y Y → Close M d n x y → M.mem y U

theorem inverse_open (p : Polish M Y d c R) {U : M.obj} (o : OpenIn M Y d U) :
    (reals M).Borel (fun r => ∃ x, M.mem x Y ∧ r.v = code M d c x ∧ M.mem x U) := by
  obtain ⟨E,hE⟩ := sep (metricSquare M Y d).box ((fstD (V.root M)).mem (V.const U))
  have eq (x y : Pt M Y) : M.atPair E x.val y.val ↔ M.mem x.val U := by
    have hb : M.mem (M.ordered x.val y.val) (metricSquare M Y d).box := (metricSquare M Y d).bound (x,y)
    rw [Sets.atPair,hE,and_iff_right hb,fst_pair]
  have op : (metricSquare M Y d).IsOpen ((metricSquare M Y d).test E) := by
    rintro ⟨x,y⟩ h
    obtain ⟨n,b⟩ := o x.val x.property ((eq x y).mp h)
    exact ⟨n,fun z a => (eq z.1 z.2).mpr (b z.1.val z.1.property a.1)⟩
  let s := identity_stream M
  have b := ((range_test s d c R).and (read_open_test s s Y d c E)).borel
  intro S σ
  obtain ⟨H,w,k⟩ := b S σ
  refine ⟨H,w,fun r => (k r).trans ?_⟩
  change RangeTest M d c R r.v ∧ ReadOpen M Y d c E r.v r.v ↔ _
  rw [range_iff p r]
  constructor
  · rintro ⟨⟨x,hx,g⟩,h⟩
    rw [g] at h
    exact ⟨x,hx,g,(eq ⟨_,hx⟩ ⟨_,hx⟩).mp ((read_open_iff p op hx hx).mp h)⟩
  · rintro ⟨x,hx,g,h⟩
    refine ⟨⟨x,hx,g⟩,?_⟩
    rw [g]
    exact (read_open_iff p op hx hx).mpr ((eq ⟨_,hx⟩ ⟨_,hx⟩).mpr h)

def Edge (M : Model.{u}) (Y d c R E r s : M.obj) :=
  (RangeTest M d c R r ∧ RangeTest M d c R s) ∧
    M.atPair E (point M Y d c r) (point M Y d c s)

theorem edge_test (p : Polish M Y d c R) (u : Stream C f) (v : Stream C g)
    {E : M.obj} (b : (metricSquare M Y d).Borel ((metricSquare M Y d).test E)) :
    Test C (fun z => Edge M Y d c R E (f z) (g z)) := by
  let F := fun z => M.ordered (point M Y d c (f z)) (point M Y d c (g z))
  have vf : DefMap M F := fun w =>
    (pointV (V.const _) (V.const _) (V.const _) (u.defn w)).ord
      (pointV (V.const _) (V.const _) (V.const _) (v.defn w))
  let a := (range_test u d c R).and (range_test v d c R)
  apply pull a vf _ _ E b
  · intro x h
    exact ⟨(⟨_,(point_spec p (u.sub x) h.1).1⟩,⟨_,(point_spec p (v.sub x) h.2).1⟩),rfl⟩
  · intro H _ o
    apply (a.and (read_open_test u v Y d c H)).on_chart
      (a.1.and ((vf (V.root M)).mem (V.const _)))
    intro x
    apply and_congr_right
    intro h
    obtain ⟨hx,e⟩ := point_spec p (u.sub x) h.1
    obtain ⟨hy,k⟩ := point_spec p (v.sub x) h.2
    exact (show ReadOpen M Y d c H (f (C.addr x)) (g (C.addr x)) ↔
      ReadOpen M Y d c H (code M d c (point M Y d c (f (C.addr x))))
        (code M d c (point M Y d c (g (C.addr x)))) from
          iff_of_eq (congr (congrArg (ReadOpen M Y d c H) e) k)).trans (read_open_iff p o hx hy)

end IU8101.FO
