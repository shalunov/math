import SharpActualEMSilverTrials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom.GuardedCode
variable {V : ZFCModel.{0}} {P L n e r H f K g i j : V.obj}

/-- A later parser record keeps the old active indices and all of
their reads. It need not keep unused parts of the original tables. -/
structure Keeps (V : ZFCModel.{0}) (L e H f : V.obj) : Prop where
  sub : V.sub L H
  reads : ∀ h u v, V.mem u L → (sharpTagAt V e h u v ↔ sharpTagAt V f h u v)

theorem Keeps.refl (V : ZFCModel.{0}) (L e : V.obj) : Keeps V L e L e :=
  ⟨fun _ h => h,fun _ _ _ _ => Iff.rfl⟩

theorem Keeps.trans (a : Keeps V L e H f) (b : Keeps V H f K g) : Keeps V L e K g :=
  ⟨fun _ h => b.sub _ (a.sub _ h),
   fun _ _ _ h => (a.reads _ _ _ h).trans (b.reads _ _ _ (a.sub _ h))⟩

theorem Program.index (p : Program V P L n e r) (il : V.mem i L) : V.mem i V.omega :=
  V.omega_ord.1 _ p.bound _ (p.sub _ il)

theorem Program.lift (p : Program V P L n e r) : V.sub L (V.succ n) :=
  fun _ il => (V.mem_succ _ _).mpr (.inl (p.sub _ il))

theorem selfSucc (V : ZFCModel.{0}) (x : V.obj) : V.mem x (V.succ x) :=
  (V.mem_succ _ _).mpr (.inr rfl)

private theorem noChild {a : Nat} (small : a < 5) :
    ¬ V.mem (sharpTag V a) (sharpChildrenTags V) := by
  intro h
  unfold sharpChildrenTags at h
  obtain ⟨x,hx,ha⟩ := (V.laws.union_spec _ _).mp h
  rcases (V.laws.pair_spec _ _ _).mp hx with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp ha with e|e
    · exact emCompiler_sharp_distinct_tags V (by omega) e
    · exact emCompiler_sharp_distinct_tags V (by omega) e
  · exact emCompiler_sharp_distinct_tags V (a := a) (b := 7) (by omega)
      (((V.laws.pair_spec _ _ _).mp ha).elim id id)

private theorem masks (V : ZFCModel.{0}) :
    V.mem (V.pair (sharpTag V 5) (sharpTag V 6)) (sharpLiteralMasks V) ∧
    V.mem (V.pair (sharpTag V 7) (sharpTag V 7)) (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  constructor
  · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

def BinaryRow (V : ZFCModel.{0}) (e n : V.obj) (u v : Nat) (i j : V.obj) :=
  ∀ h k, sharpTagAt V e h n k ↔ Entry (V := V) (sharpTag V u) (sharpTag V v) i j h k

theorem Keeps.row {u v : Nat} (keep : Keeps V L e H f) (nl : V.mem n L)
    (row : BinaryRow V e n u v i j) : BinaryRow V f n u v i j :=
  fun h k => (keep.reads h n k nl).symm.trans (row _ _)

theorem Program.addAtom (p : Program V P L n e r) {u v : Nat}
    (small : u < v) (lt : v < 5)
    (mask : V.mem (V.pair (sharpTag V u) (sharpTag V v)) (sharpLiteralMasks V))
    (iw : V.mem i V.omega) (jw : V.mem j V.omega) :
    ∃ f g, Program V P (V.succ n) (V.succ n) f g ∧
      Keeps V L e (V.succ n) f ∧ BinaryRow V f n u v i j := by
  obtain ⟨f,g,q,keep,row,_,_⟩ := p.append (emCompiler_sharp_tag_natural V u)
    (emCompiler_sharp_tag_natural V v) iw jw V.laws.infinity.1.1 mask
    (fun eq => (emCompiler_sharp_distinct_tags V (by omega) eq).elim)
    (fun h => (noChild (by omega) h).elim) (fun h => (noChild lt h).elim)
  exact ⟨f,g,q,⟨p.lift,keep⟩,row⟩

private theorem rankAbove (iw : V.mem i V.omega) (jw : V.mem j V.omega) :
    ∃ k, V.mem k V.omega ∧ V.mem i k ∧ V.mem j k := by
  rcases V.omega_ord.2.2 _ _ iw jw with e|ij|ji
  · subst j
    exact ⟨_,V.laws.infinity.1.2 _ iw,selfSucc _ _,selfSucc _ _⟩
  · exact ⟨_,V.laws.infinity.1.2 _ jw,(V.mem_succ _ _).mpr (.inl ij),selfSucc _ _⟩
  · exact ⟨_,V.laws.infinity.1.2 _ iw,selfSucc _ _,(V.mem_succ _ _).mpr (.inl ji)⟩

theorem Program.addImp (p : Program V P L n e r) (il : V.mem i L) (jl : V.mem j L) :
    ∃ f g, Program V P (V.succ n) (V.succ n) f g ∧
      Keeps V L e (V.succ n) f ∧ BinaryRow V f n 5 6 i j := by
  have iw := p.index il
  have jw := p.index jl
  obtain ⟨k,kw,ik,jk⟩ := rankAbove (p.rank.2 _ iw).1 (p.rank.2 _ jw).1
  obtain ⟨f,g,q,keep,row,_,_⟩ := p.append (emCompiler_sharp_tag_natural V 5)
    (emCompiler_sharp_tag_natural V 6) iw jw kw (masks V).1
    (fun eq => (emCompiler_sharp_distinct_tags V (by decide) eq).elim)
    (fun _ => ⟨il,ik⟩) (fun _ => ⟨jl,jk⟩)
  exact ⟨f,g,q,⟨p.lift,keep⟩,row⟩

theorem Program.addAll (p : Program V P L n e r) (il : V.mem i L) :
    ∃ f g, Program V P (V.succ n) (V.succ n) f g ∧
      Keeps V L e (V.succ n) f ∧ sharpTagAt V f (sharpTag V 7) n i := by
  have iw := p.index il
  have rw := V.laws.infinity.1.2 _ (p.rank.2 _ iw).1
  obtain ⟨f,g,q,keep,row,_,_⟩ := p.append (emCompiler_sharp_tag_natural V 7)
    (emCompiler_sharp_tag_natural V 7) iw iw rw (masks V).2 (fun _ => rfl)
    (fun _ => ⟨il,selfSucc _ _⟩) (fun _ => ⟨il,selfSucc _ _⟩)
  exact ⟨f,g,q,⟨p.lift,keep⟩,(row _ _).mpr (.inl ⟨rfl,rfl⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom.GuardedCode
