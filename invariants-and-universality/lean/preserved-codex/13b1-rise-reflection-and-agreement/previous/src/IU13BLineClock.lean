import IU13BLJoined

namespace IU13B.ModelBT.Line.Cuts
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {L : Line M} {P S f m W F x y z : M.obj}
set_option maxHeartbeats 2000000

theorem clock (p : M.Product L.X L.X P) (a : M.Map L.plus P L.X)
    (hz : M.mem L.z L.X) (ho : M.mem L.o L.X) :
    ∃ N, M.Map N M.omega L.X ∧ M.app N M.empty = L.z ∧
      ∀ i, M.mem i M.omega → M.app N (M.succ i) = L.add (M.app N i) L.o := by
  obtain ⟨T,t⟩ := M.relate L.X L.X (push L.plus (M.env L.o))
    (fun s => ∃ x, x = M.ordered (s 0) (s 3) ∧ M.atPair (s 2) x (s 1)) (by sets16410)
  simp only [push,env,show ∀ (z : M.obj) (P : M.obj → Prop), (∃ x, x = z ∧ P x) ↔ P z from
    fun _ _ => exists_eq_left] at t
  change M.Rel L.X L.X T (fun x y => M.atPair L.plus (M.ordered x L.o) y) at t
  obtain ⟨g,h,v⟩ := select t fun x hx => ⟨_,a.2 _ ((p _).mpr ⟨x,L.o,hx,ho,rfl⟩)⟩
  obtain ⟨u,j,k⟩ := M.iterate h hz
  refine ⟨u,j,map_at j k.1,?_⟩
  intro i hi
  exact (M.run_eval h j k i hi).trans (map_at a (v _ (j.2 _ hi).1)).symm

/-- The range of the internal iteration by one cannot have
an upper bound. The range and supremum are both taken in M. -/
theorem unbounded (p : M.Product L.X L.X P) (a : M.Map L.plus P L.X)
    (hz : M.mem L.z L.X) (ho : M.mem L.o L.X) (pos : L.lt L.z L.o)
    (zero : ∀ x, M.mem x L.X → L.add x L.z = x)
    (comm : ∀ x y, M.mem x L.X → M.mem y L.X → L.add x y = L.add y x)
    (neg : ∃ y, M.mem y L.X ∧ L.add L.o y = L.z)
    (assoc : ∀ x y z, M.mem x L.X → M.mem y L.X → M.mem z L.X →
      L.add (L.add x y) z = L.add x (L.add y z))
    (irr : ∀ x, M.mem x L.X → ¬L.lt x x)
    (total : ∀ x y, M.mem x L.X → M.mem y L.X → x = y ∨ L.lt x y ∨ L.lt y x)
    (trans : ∀ x y z, M.mem x L.X → M.mem y L.X → M.mem z L.X →
      L.lt x y → L.lt y z → L.lt x z)
    (shift : ∀ x y z, M.mem x L.X → M.mem y L.X → M.mem z L.X →
      L.lt x y → L.lt (L.add x z) (L.add y z))
    (sup : ∀ A, M.sub A L.X → (∃ x, M.mem x A) →
      (∃ u, M.mem u L.X ∧ ∀ x, M.mem x A → L.le x u) →
      ∃ r, M.mem r L.X ∧ (∀ x, M.mem x A → L.le x r) ∧
        ∀ u, M.mem u L.X → (∀ x, M.mem x A → L.le x u) → L.le r u) :
    ∃ N, M.Map N M.omega L.X ∧ M.app N M.empty = L.z ∧
      (∀ i, M.mem i M.omega → M.app N (M.succ i) = L.add (M.app N i) L.o) ∧
      ∀ x, M.mem x L.X → ∃ i, M.mem i M.omega ∧ L.lt x (M.app N i) := by
  obtain ⟨N,n,b,h⟩ := clock p a hz ho
  obtain ⟨A,c⟩ := M.cut L.X (push M.omega (M.env N))
    (fun s => ∃ i, M.mem i (s 1) ∧ M.atPair (s 2) i (s 0)) (by sets16410)
  change ∀ x, M.mem x A ↔ M.mem x L.X ∧ ∃ i, M.mem i M.omega ∧ M.atPair N i x at c
  have inside i (hi : M.mem i M.omega) := (c _).mpr ⟨(n.2 _ hi).1,i,hi,(n.2 _ hi).2⟩
  refine ⟨N,n,b,h,?_⟩
  intro x hx
  apply Classical.byContradiction
  intro bad
  have upper (y) (hy : M.mem y A) : L.le y x := by
    obtain ⟨q,i,hi,v⟩ := (c _).mp hy
    rcases total y x q hx with e|e|e
    · exact .inl e
    · exact .inr e
    exact (bad ⟨i,hi,by rwa [map_at n v]⟩).elim
  obtain ⟨r,hr,u,l⟩ := sup A (fun _ j => ((c _).mp j).1)
    ⟨_,inside _ M.laws.infinity.1.1⟩ ⟨_,hx,upper⟩
  obtain ⟨d,hd,j⟩ := neg
  have lt := shift _ _ _ hz ho hd pos
  rw [j,comm _ _ hz hd,zero _ hd] at lt
  have less := shift _ _ _ hd hz hr lt
  rw [comm _ _ hd hr,comm _ _ hz hr,zero _ hr] at less
  have rd : M.mem (L.add r d) L.X := (a.2 _ ((p _).mpr ⟨r,d,hr,hd,rfl⟩)).1
  have sub (y) (hy : M.mem y A) : L.le y (L.add r d) := by
    obtain ⟨q,i,hi,v⟩ := (c _).mp hy
    have g := u _ (inside _ (M.laws.infinity.1.2 _ hi))
    rw [h i hi,map_at n v] at g
    have e : L.add (L.add y L.o) d = y := by rw [assoc _ _ _ q ho hd,j,zero _ q]
    rcases g with t|t
    · exact .inl (e.symm.trans (congrArg (fun w => L.add w d) t))
    have t' := shift _ _ _ (show M.mem (L.add y L.o) L.X from
      (a.2 _ ((p _).mpr ⟨_,_,q,ho,rfl⟩)).1) hr hd t
    exact .inr (by rwa [e] at t')
  rcases l _ rd sub with e|e
  · rw [←e] at less
    exact irr _ hr less
  exact irr _ hr (trans _ _ _ hr rd hr e less)

end IU13B.ModelBT.Line.Cuts
