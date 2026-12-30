import IU13BEmbLogic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.CopyTable
variable {M : ZFCModel.{0}}

private def LiteralAtom (M : ZFCModel.{0}) (U D i j : M.obj) (eq : Prop) :=
  ∀ s, M.mem s D ↔ M.mem s U ∧ ∃ x y, M.atPair s i x ∧ M.atPair s j y ∧
    ((eq ∧ x = y) ∨ (¬eq ∧ M.mem x y))

private theorem literal {n X U D i j : M.obj} (eq : Prop)
    (c : codes M n X U) (ni : M.mem i n) (nj : M.mem j n) :
    LiteralAtom M U D i j eq ↔ atom M U D i j eq := by
  unfold LiteralAtom atom
  refine forall_congr' fun s => ?_
  apply iff_congr Iff.rfl
  refine and_congr_right fun su => ?_
  have m := (c s).mp su
  constructor
  · rintro ⟨x,y,ix,jy,test⟩
    rwa [map_at m ix,map_at m jy]
  · exact fun test => ⟨_,_,(m.2 _ ni).2,(m.2 _ nj).2,test⟩

private theorem column_form (M : ZFCModel.{0}) (n X s t i : Nat) :
    M.D (fun q => column M (q n) (q X) (q s) (q t) (q i)) := by
  have d : M.D (fun q => M.Map (q s) (q n) (q X) ∧ M.Map (q t) (q n) (q X) ∧
      ∀ h, M.mem h (q n) → h ≠ q i → ∃ x, M.atPair (q s) h x ∧ M.atPair (q t) h x) := by
    sets16410
  refine d.congr ?_
  intro q
  unfold column
  refine and_congr_right fun a => and_congr_right fun b => ?_
  constructor
  · intro p h hn hi
    obtain ⟨x,ax,bx⟩ := p _ hn hi
    exact (map_at a ax).trans (map_at b bx).symm
  · intro p h hn hi
    exact ⟨_,(a.2 _ hn).2,(p _ hn hi).symm ▸ (b.2 _ hn).2⟩

private def Table (M : ZFCModel.{0}) (n X Y U V H : M.obj) :=
  (∀ i j, M.mem i n → M.mem j n → ∀ D E,
    ((LiteralAtom M U D i j True ∧ LiteralAtom M V E i j True) ∨
      (LiteralAtom M U D i j False ∧ LiteralAtom M V E i j False)) → M.atPair H D E) ∧
  (∀ D E, M.atPair H D E → ∀ P Q, minus M U D P → minus M V E Q → M.atPair H P Q) ∧
  (∀ D E P Q, M.atPair H D E → M.atPair H P Q →
    ∀ L R, meet M D P L → meet M E Q R → M.atPair H L R) ∧
  ∀ i, M.mem i n → ∀ D E, M.atPair H D E → ∀ P Q,
    project M n X D i P → project M n Y E i Q → M.atPair H P Q

private theorem exact_table {n X Y U V H : M.obj}
    (a : codes M n X U) (b : codes M n Y V) :
    Table M n X Y U V H ↔ Closed M n X Y U V H := by
  constructor
  · rintro ⟨t,r,s,u⟩
    refine ⟨?_,r,s,u⟩
    intro i j ii jj D E test
    apply t _ _ ii jj
    rwa [literal True a ii jj,literal True b ii jj,literal False a ii jj,literal False b ii jj]
  · intro c
    refine ⟨?_,c.neg,c.conj,c.some⟩
    intro i j ii jj D E test
    rw [literal True a ii jj,literal True b ii jj,literal False a ii jj,literal False b ii jj] at test
    exact c.atoms _ _ ii jj _ _ test

private theorem table_form (M : ZFCModel.{0}) (n X Y U V H : Nat) :
    M.D (fun q => Table M (q n) (q X) (q Y) (q U) (q V) (q H)) := by
  unfold Table LiteralAtom minus meet project
  simp only [true_and,not_true_eq_false,false_and,or_false,not_false_eq_true,false_or]
  repeat first | apply column_form | apply D.atPair | apply D.atom | apply D.equal |
    apply D.both | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.every | apply D.some

/-- One internal relation tests an intermediate interpretation with both
orientations on its left leg. This allows a stage map to be used in either
direction, with no inverse embedding. -/
def Aligned (M : ZFCModel.{0}) (n X Y Z U V W D E : M.obj) :=
  ∃ F, M.sub F V ∧
    (∀ H, Closed M n X Y U V H → M.atPair H D F) ∧
    (∀ H, Closed M n Y X V U H → M.atPair H F D) ∧
    (∀ H, Closed M n Y Z V W H → M.atPair H F E)

theorem aligned_relation {n X Y Z U V W : M.obj}
    (a : codes M n X U) (b : codes M n Y V) (c : codes M n Z W) :
    ∃ R, M.Rel (M.power U) (M.power W) R (Aligned M n X Y Z U V W) := by
  obtain ⟨R,r⟩ := M.relate (M.power U) (M.power W)
    (push n (push X (push Y (push Z (push U (push V (M.env W)))))))
    (fun q => ∃ F, M.sub F (q 7) ∧
     (∀ H, Table M (q 2) (q 3) (q 4) (q 6) (q 7) H → M.atPair H (q 0) F) ∧
     (∀ H, Table M (q 2) (q 4) (q 3) (q 7) (q 6) H → M.atPair H F (q 0)) ∧
     (∀ H, Table M (q 2) (q 4) (q 5) (q 7) (q 8) H → M.atPair H F (q 1)))
    (by repeat first | apply table_form | apply D.sub | apply D.atPair |
          apply D.both | apply D.imp | apply D.every | apply D.some)
  refine ⟨R,r.1,?_⟩
  intro D E du ew
  refine (r.2 _ _ du ew).trans ?_
  change (∃ F, M.sub F V ∧ (∀ H, Table M n X Y U V H → M.atPair H D F) ∧
    (∀ H, Table M n Y X V U H → M.atPair H F D) ∧
    (∀ H, Table M n Y Z V W H → M.atPair H F E)) ↔ _
  simp only [Aligned, exact_table a b, exact_table b a, exact_table b c]

end IU13B2.Dyadic.InternalTree.Loom.CopyTable
