import IU13BLzIntervalsAffine

/-! First-order membership formula for a sequence of affine pullbacks.
The entry at i uses the positive radius represented by succ i. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {X Y a c i I J t r s N A D f h : M.obj}

def TableAt (M : ZFCModel.{u}) (op x y z : M.obj) : Prop :=
  ∃ p, p = M.ordered x y ∧ M.atPair op p z

theorem def_table_at (M : ZFCModel.{u}) (op x y z : Nat) :
    M.D (fun u => TableAt M (u op) (u x) (u y) (u z)) := by
  unfold TableAt
  int16410

def FormulaAt (M : ZFCModel.{u}) (plus times a d I f : M.obj) : Prop :=
  ∀ x, M.mem x I → ∃ z y, M.atPair f x y ∧ TableAt M times d x z ∧ TableAt M plus z a y

theorem def_formula_at (M : ZFCModel.{u}) (plus times a d I f : Nat) :
    M.D (fun u => FormulaAt M (u plus) (u times) (u a) (u d) (u I) (u f)) := by
  unfold FormulaAt
  repeat first | apply def_table_at | apply D.every | apply D.imp | apply D.atom |
    apply D.some | apply D.both | apply D.atPair

def Chart (M : ZFCModel.{u}) (X plus times order zero I N A i D : M.obj) : Prop :=
  ∃ k c a d f, k = M.succ i ∧ M.atPair N k c ∧ M.mem a X ∧ M.atPair order zero d ∧
    TableAt M plus c a zero ∧ TableAt M plus a d c ∧ M.Map f I X ∧
    FormulaAt M plus times a d I f ∧
    ∀ x y v w, M.atPair f x v → M.atPair f y w → (M.atPair D x y ↔ M.atPair A v w)

theorem chart_relation (L : Line M) (I N A Q : M.obj) :
    ∃ R, M.Rel M.omega (M.power Q) R (Chart M L.X L.plus L.times L.order L.z I N A) :=
  M.relate M.omega (M.power Q)
    (push L.X (push L.plus (push L.times (push L.order (push L.z (push I (push N (M.env A))))))))
    (fun u => Chart M (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 0) (u 1))
    (by
      unfold Chart
      repeat first | apply def_formula_at | apply def_table_at | apply D.graph |
        apply D.succEq | apply D.atPair | apply D.atom | apply D.both | apply D.iff |
        apply D.some | apply D.every | apply D.imp)

theorem table_val {op x y z : M.obj} (m : M.Map op X Y) (u : TableAt M op x y z) :
    M.productAt op x y = z := by
  obtain ⟨_,rfl,p⟩ := u
  exact map_at m p

theorem encode_chart (l : L.Valid) (n : Naturals M L N)
    (hi : M.mem i M.omega) (ha : M.mem a L.X) (eq : L.add (M.app N (M.succ i)) a = L.z)
    (u : Segment M L.X L.order L.z L.o I) (w : Segment M L.X L.order a (M.app N (M.succ i)) J)
    (m : M.Map f I J) (aff : Affine M L a (M.app N (M.succ i)) I f)
    (e : SquareInverse M I f A D) : Chart M L.X L.plus L.times L.order L.z I N A i D := by
  obtain ⟨d,hp,q,p⟩ := aff
  have h' := M.laws.infinity.1.2 _ hi
  have hc := (n.map.2 _ h').1
  obtain ⟨P,H,add,mul,_⟩ := l.tables
  have ad (x y) (hx : M.mem x L.X) (hy : M.mem y L.X) :
      TableAt M L.plus x y (L.add x y) := ⟨_,rfl,(add.2 _ ((H _).mpr ⟨_,_,hx,hy,rfl⟩)).2⟩
  have hd := (less l hp).2
  refine ⟨_,_,a,d,f,rfl,(n.map.2 _ h').2,ha,hp,eq ▸ ad _ _ hc ha,q ▸ ad _ _ ha hd,
    ⟨m.1,fun _ y => ⟨((w _).mp (m.2 _ y).1).1,(m.2 _ y).2⟩⟩,?_,?_⟩
  · intro x hx
    have h := ((u _).mp hx).1
    exact ⟨_,_,(m.2 _ hx).2,⟨_,rfl,(mul.2 _ ((H _).mpr ⟨d,x,hd,h,rfl⟩)).2⟩,
      (p x hx).symm ▸ ad _ _ (mul_in l hd h) ha⟩
  · intro x y v z r' t'
    rw [←map_at m r',←map_at m t']
    exact e _ _ (pair_domain m r').1 (pair_domain m t').1

theorem add_cancel {x y z : M.obj} (l : L.Valid) (hx : M.mem x L.X)
    (hy : M.mem y L.X) (hz : M.mem z L.X) (e : L.add z x = L.add z y) : x = y := by
  rw [l.add_comm _ _ hz hx,l.add_comm _ _ hz hy] at e
  rcases l.total _ _ hx hy with h'|h'|h'
  · exact h'
  · exact (not_back l (add_shift l h' hz) (.inl e.symm)).elim
  · exact (not_back l (add_shift l h' hz) (.inl e)).elim

theorem decode_chart (l : L.Valid) (n : Naturals M L N)
    (hi : M.mem i M.omega) (ha : M.mem a L.X) (eq : L.add (M.app N (M.succ i)) a = L.z)
    (aff : Affine M L a (M.app N (M.succ i)) I f)
    (e : Chart M L.X L.plus L.times L.order L.z I N A i D) : SquareInverse M I f A D := by
  obtain ⟨_,c',a',d,F,rfl,z,m,v,s',p,_,q,w⟩ := e
  have tie := map_at n.map z
  subst c'
  obtain ⟨P,_,add,mul,_⟩ := l.tables
  have ea := add_cancel l m ha (n.map.2 _ (M.laws.infinity.1.2 _ hi)).1
    ((table_val add s').trans eq.symm)
  subst a'
  obtain ⟨d',v',p',j⟩ := aff
  have ed := add_cancel l (less l v).2 (less l v').2 ha ((table_val add p).trans p'.symm)
  subst d'
  have eval (x) (hx : M.mem x I) : M.atPair F x (M.app f x) := by
    obtain ⟨a₁,a₂,b,y,z'⟩ := q x hx
    have k : L.mul d x = a₁ := table_val mul y
    have a₃ : L.add a₁ a = a₂ := table_val add z'
    rw [j x hx,k,a₃]
    exact b
  exact fun x y hx hy => w x y _ _ (eval _ hx) (eval _ hy)

end IU13B.ModelBT.Line.Intervals
