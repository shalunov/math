import IU13BLzTotal

/-! Inverse images of Borel events through maps with different source
and target topologies, all of them internal to M. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {X Y Z t r p b c f g U W : M.obj}

def Cont (M : ZFCModel.{u}) (X t Y r f : M.obj) : Prop :=
  M.Map f X Y ∧ ∀ V, M.mem V r → ∃ U, M.mem U t ∧ Pre M X f V U

theorem composition (hf : Cont M X t Y r f) (hg : Cont M Y r Z p g) :
    ∃ h, Cont M X t Z p h ∧ ∀ x, M.mem x X → M.app h x = M.app g (M.app f x) := by
  obtain ⟨R,H⟩ := M.relate X Z (push f (M.env g))
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) y (s 1)) (by int16410)
  change M.Rel X Z R (fun x z => ∃ y, M.atPair f x y ∧ M.atPair g y z) at H
  obtain ⟨h,m,q⟩ := select H fun x hx => ⟨_,(hg.1.2 _ (hf.1.2 _ hx).1).1,
    _,(hf.1.2 _ hx).2,(hg.1.2 _ (hf.1.2 _ hx).1).2⟩
  have e (x) (hx : M.mem x X) : M.app h x = M.app g (M.app f x) := by
    obtain ⟨y,a,d⟩ := q x hx
    rw [map_at hf.1 a,map_at hg.1 d]
  refine ⟨h,⟨m,?_⟩,e⟩
  intro V hv
  obtain ⟨D,d,w⟩ := hg.2 _ hv
  obtain ⟨A,a,u⟩ := hf.2 _ d
  refine ⟨A,a,fun x => (u _).trans (and_congr_right ?_)⟩
  intro hx
  rw [e _ hx,w]
  exact ⟨And.right,fun i => ⟨(hf.1.2 _ hx).1,i⟩⟩

theorem pull (B : Generated M X t b) (C : Generated M Y r c)
    (h : Cont M X t Y r f) (v : M.mem W c) :
    ∃ A, M.mem A b ∧ Pre M X f W A := by
  obtain ⟨s,j⟩ := M.cut (M.power Y) (push b (push X (M.env f)))
    (fun a => ∃ U, M.mem U (a 1) ∧ ∀ x, M.mem x U ↔ M.mem x (a 2) ∧
      ∃ y, M.atPair (a 3) x y ∧ M.mem y (a 0)) (by int16410)
  have S (V) : M.mem V s ↔ M.sub V Y ∧ ∃ U, M.mem U b ∧ Pre M X f V U := by
    rw [j,M.laws.power_spec]
    exact and_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl
      (forall_congr' fun _ => iff_congr Iff.rfl (and_congr_right fun hx => inv_iff h.1 hx)))
  have op : M.sub r s := by
    intro V hv
    obtain ⟨U,a,d⟩ := h.2 _ hv
    exact (S _).mpr ⟨C.sigma.sets _ (C.opens _ hv),U,B.opens _ a,d⟩
  have sub (V) (m : M.mem V s) := ((S _).mp m).1
  suffices D : SigmaOn M Y s from ((S W).mp (C.least _ D op _ v)).2
  refine ⟨sub,(S _).mpr ⟨fun _ a => a,X,B.sigma.full,fun x =>
    ⟨fun a => ⟨a,(h.1.2 _ a).1⟩,And.left⟩⟩,?_,?_⟩
  · intro V hv
    obtain ⟨U,m,n⟩ := ((S _).mp hv).2
    obtain ⟨E,q,j'⟩ := B.sigma.compl U m
    obtain ⟨F,l⟩ := difference (M := M) Y V
    refine ⟨F,(S _).mpr ⟨fun _ a => ((l _).mp a).1,E,q,fun x => ?_⟩,l⟩
    rw [j',n,l]
    exact and_congr_right fun hx => ⟨fun k => ⟨(h.1.2 _ hx).1,fun u => k ⟨hx,u⟩⟩,
      fun k u => k.2 u.2⟩
  · intro e he
    obtain ⟨R,H⟩ := M.relate M.omega b (push e (push X (M.env f)))
      (fun a => ∃ V, M.atPair (a 2) (a 0) V ∧ ∀ x, M.mem x (a 1) ↔ M.mem x (a 3) ∧
        ∃ y, M.atPair (a 4) x y ∧ M.mem y V) (by int16410)
    change M.Rel M.omega b R (fun i U => ∃ V, M.atPair e i V ∧
      ∀ x, M.mem x U ↔ M.mem x X ∧ InverseAt M f x V) at H
    obtain ⟨g,hg,q⟩ := select H fun i hi => by
      obtain ⟨U,m,u⟩ := ((j _).mp (he.2 _ hi).1).2
      exact ⟨_,m,_,(he.2 _ hi).2,u⟩
    have p' (i) (hi : M.mem i M.omega) : Pre M X f (M.app e i) (M.app g i) := by
      obtain ⟨V,m,u⟩ := q _ hi
      rw [map_at he m]
      exact fun x => (u x).trans (and_congr_right fun a => inv_iff h.1 a)
    obtain ⟨V,hv,w⟩ := union_set he sub
    obtain ⟨U,hu,o⟩ := B.sigma.union _ hg
    refine ⟨V,(S _).mpr ⟨hv,U,hu,fun x => ?_⟩,w⟩
    rw [o,w]
    constructor
    · rintro ⟨i,hi,m⟩
      have c' := (p' i hi x).mp m
      exact ⟨c'.1,i,hi,c'.2⟩
    · rintro ⟨m,i,hi,d⟩
      exact ⟨i,hi,(p' i hi x).mpr ⟨m,d⟩⟩

end IU13B.ModelBT.Line.Intervals
