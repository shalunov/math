import CountableAtoms1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {d B V : M.obj}

def Defines (M : ZFCModel.{0}) (B V : M.obj) (P : M.obj → Prop) :=
  ∃ C, M.mem C B ∧ ∀ x, M.mem x C ↔ M.mem x V ∧ P x

theorem Defines.lift {D : M.obj} {P : M.obj → Prop}
    (h : Defines M B V P) (s : M.sub B D) : Defines M D V P := by
  obtain ⟨C,c,e⟩ := h
  exact ⟨C,s _ c,e⟩

theorem Defines.congr {P Q : M.obj → Prop} (h : Defines M B V P)
    (j : ∀ x, M.mem x V → (P x ↔ Q x)) : Defines M B V Q := by
  obtain ⟨C,c,e⟩ := h
  exact ⟨C,c,fun x => (e _).trans (and_congr_right (j x))⟩

theorem Counted.insert {P : M.obj → Prop} (h : Counted M V B)
    (g : ∃ C, ∀ x, M.mem x C ↔ M.mem x V ∧ P x) :
    ∃ D, Counted M V D ∧ M.sub B D ∧ Defines M D V P := by
  obtain ⟨C,c⟩ := g
  obtain ⟨D,a,b,e⟩ := h.add (x := C) (fun _ t => ((c _).mp t).1)
  exact ⟨D,a,b,C,e,c⟩

structure Atoms (d V B : M.obj) : Prop where
  eq : Defines M B V (fun x => M.app x M.empty = M.app x M.one)
  unit : Defines M B V (fun x => M.app x M.empty = G.id)
  inv : Defines M B V (fun x => G.inverse (M.app x M.empty) = M.app x M.one)
  mul : Defines M B V (fun x => G.prod (M.app x M.empty) (M.app x M.one) = M.app x M.two)
  ball : ∀ q : Radius M, Defines M B V (fun x => q.small d (M.app x M.empty) (M.app x M.one))

theorem Atoms.lift {D : M.obj} (h : Atoms G d V B) (s : M.sub B D) :
    Atoms G d V D :=
  ⟨h.eq.lift s,h.unit.lift s,h.inv.lift s,h.mul.lift s,fun q => (h.ball q).lift s⟩

theorem atomic_family (d : M.obj) (v : ∀ x, M.mem x V ↔ M.Map x M.omega G.carrier) :
    ∃ B, Counted M V B ∧ M.mem V B ∧ Atoms G d V B := by
  obtain ⟨Q,q,count⟩ := fractions M
  obtain ⟨B,b,balls⟩ := ball_atoms M V d Q count
  obtain ⟨A,a,i,eq⟩ := b.insert (P := fun x => ∃ y, M.atPair x M.empty y ∧ M.atPair x M.one y)
    (M.cut V (push M.empty (M.env M.one))
      (fun s => ∃ y, M.atPair (s 0) (s 1) y ∧ M.atPair (s 0) (s 2) y) (by sets16410))
  obtain ⟨D,c,j,unit⟩ := a.insert (P := fun x => M.atPair x M.empty G.id)
    (M.cut V (push M.empty (M.env G.id)) (fun s => M.atPair (s 0) (s 1) (s 2)) (by sets16410))
  obtain ⟨E,e,k,inv⟩ := c.insert (P := fun x => ∃ y z, M.atPair x M.empty y ∧
      M.atPair x M.one z ∧ M.atPair G.inv y z)
    (M.cut V (push M.empty (push M.one (M.env G.inv)))
      (fun s => ∃ y z, M.atPair (s 0) (s 1) y ∧ M.atPair (s 0) (s 2) z ∧
        M.atPair (s 3) y z) (by sets16410))
  obtain ⟨H,f,l,mul⟩ := e.insert (P := fun x => ∃ u w z, M.atPair x M.empty u ∧
      M.atPair x M.one w ∧ M.atPair x M.two z ∧ Mult M G.mul u w z)
    (M.cut V (push M.empty (push M.one (push M.two (M.env G.mul))))
      (fun s => ∃ u w z, M.atPair (s 0) (s 1) u ∧ M.atPair (s 0) (s 2) w ∧
        M.atPair (s 0) (s 3) z ∧ Mult M (s 4) u w z) (by unfold Mult; sets16410))
  obtain ⟨T,t,o,top⟩ := f.add (x := V) (fun _ h => h)
  have z := M.laws.infinity.1.1
  have one : M.mem M.one M.omega := M.laws.infinity.1.2 _ z
  have two : M.mem M.two M.omega := M.laws.infinity.1.2 _ one
  refine ⟨T,t,top,⟨?_,?_,?_,?_,?_⟩⟩
  · apply ((((eq.lift j).lift k).lift l).lift o).congr
    intro x hx
    have m := (v _).mp hx
    exact ⟨fun ⟨_,p,r⟩ => (map_at m p).trans (map_at m r).symm,fun h =>
      ⟨_,(m.2 _ z).2,h.symm ▸ (m.2 _ one).2⟩⟩
  · apply (((unit.lift k).lift l).lift o).congr
    intro x hx
    have m := (v _).mp hx
    exact ⟨map_at m,fun h => h ▸ (m.2 _ z).2⟩
  · apply ((inv.lift l).lift o).congr
    intro x hx
    have m := (v _).mp hx
    constructor
    · rintro ⟨_,_,p,r,s⟩
      rw [map_at m p,map_at m r]
      exact map_at G.unary s
    · intro h
      refine ⟨_,_,(m.2 _ z).2,(m.2 _ one).2,?_⟩
      rw [← h]
      exact (G.unary.2 _ (m.2 _ z).1).2
  · apply (mul.lift o).congr
    intro x hx
    have m := (v _).mp hx
    rw [← mult_iff G (m.2 _ z).1 (m.2 _ one).1]
    refine ⟨?_,fun h => ⟨_,_,_,(m.2 _ z).2,(m.2 _ one).2,(m.2 _ two).2,h⟩⟩
    rintro ⟨_,_,_,p,r,s,h⟩
    rw [map_at m p,map_at m r,map_at m s]
    exact h
  · intro u
    obtain ⟨C,hc,sec⟩ := balls _ (q.has u)
    refine ⟨C,o _ (l _ (k _ (j _ (i _ hc)))),fun x => (sec _).trans
      (and_congr_right fun hx => ?_)⟩
    have m := (v _).mp hx
    refine Iff.trans ?_ (test_iff (q := u))
    refine ⟨?_,fun h => ⟨_,_,(m.2 _ z).2,(m.2 _ one).2,h⟩⟩
    rintro ⟨_,_,p,r,h⟩
    rw [map_at m p,map_at m r]
    exact h

end IU1796.History
