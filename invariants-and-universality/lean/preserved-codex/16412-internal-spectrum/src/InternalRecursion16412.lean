import InternalMinimum16412

/-! Internal recursion with set-valued stages on an arbitrary model
ordinal. The step reads the union of the earlier stages. Separation
and foundation are always in the membership model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {I X f r s i : M.obj}

def Prefix (N : ZFCModel.{u}) (X r i A : N.obj) :=
  ∀ z, N.mem z A ↔ N.mem z X ∧ ∃ j, N.mem j i ∧ N.atPair r j z

def StepRow (N : ZFCModel.{u}) (X f r i : N.obj) :=
  ∃ A, Prefix N X r i A ∧ ∀ z, N.mem z X →
    (N.atPair r i z ↔ MulAt N f i A z)

def RunTo (N : ZFCModel.{u}) (X f r i : N.obj) :=
  StepRow N X f r i ∧ ∀ j, N.mem j i → StepRow N X f r j

theorem dPrefix (N : ZFCModel.{u}) (x r i a : Nat) :
    N.D (fun s => Prefix N (s x) (s r) (s i) (s a)) := by
  unfold Prefix
  sets16410

theorem dStepRow (N : ZFCModel.{u}) (x f r i : Nat) :
    N.D (fun s => StepRow N (s x) (s f) (s r) (s i)) := by
  unfold StepRow
  repeat' first | apply dPrefix | apply dMul | apply D.atom | apply D.atPair | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

theorem dRunTo (N : ZFCModel.{u}) (x f r i : Nat) :
    N.D (fun s => RunTo N (s x) (s f) (s r) (s i)) := by
  unfold RunTo
  repeat' first | apply dStepRow | apply D.both | apply D.atom | apply D.imp | apply D.every

theorem make_prefix (N : ZFCModel.{u}) (X r i : N.obj) : ∃ A, Prefix N X r i A :=
  N.cut X (push i (N.env r))
    (fun t => ∃ j, N.mem j (t 1) ∧ N.atPair (t 2) j (t 0)) (by sets16410)

theorem Prefix.sub {A} (h : Prefix M X r i A) : M.sub A X :=
  fun _ hz => ((h _).mp hz).1

theorem Prefix.unique {A B} (h : Prefix M X r i A) (h' : Prefix M X r i B) : A = B :=
  M.laws.ext _ _ fun z => (h z).trans (h' z).symm

theorem agree_prefix {A B} (hr : Prefix M X r i A) (hs : Prefix M X s i B)
    (he : ∀ j, M.mem j i → ∀ z, M.mem z X → (M.atPair r j z ↔ M.atPair s j z)) : A = B := by
  apply M.laws.ext
  intro z
  rw [hr z,hs z]
  exact and_congr_right fun hz => exists_congr fun j => and_congr_right fun hj => he j hj z hz

theorem agree_rows (ho : M.Ordinal i) (hr : RunTo M X f r i) (hs : RunTo M X f s i)
    (z) (hz : M.mem z X) : M.atPair r i z ↔ M.atPair s i z := by
  obtain ⟨B,hB⟩ := M.cut (M.succ i) (push X (push r (M.env s)))
    (fun t => ∃ x, M.mem x (t 1) ∧ ¬(M.atPair (t 2) (t 0) x ↔ M.atPair (t 3) (t 0) x))
    (by sets16410)
  change ∀ j, M.mem j B ↔ M.mem j (M.succ i) ∧
    ∃ x, M.mem x X ∧ ¬(M.atPair r j x ↔ M.atPair s j x) at hB
  by_contra hn
  obtain ⟨j,hj,hmin⟩ := M.laws.foundation B (nonempty_set (M := M)
    ((hB i).mpr ⟨(M.mem_succ _ _).mpr (.inr rfl),z,hz,hn⟩))
  obtain ⟨hit,x,hx,ne⟩ := (hB j).mp hj
  have get {u} (h : RunTo M X f u i) : StepRow M X f u j := by
    rcases (M.mem_succ _ _).mp hit with h'|h'
    · exact h.2 j h'
    · exact h'.symm ▸ h.1
  obtain ⟨a,ha,h⟩ := get hr
  obtain ⟨b,hb,k⟩ := get hs
  have eq : a = b := by
    apply agree_prefix ha hb
    intro l hl y hy
    have hi : M.mem l i := by
      rcases (M.mem_succ _ _).mp hit with h'|h'
      · exact ho.1 _ h' _ hl
      · exact h' ▸ hl
    exact Classical.byContradiction fun bad => hmin _ hl
      ((hB _).mpr ⟨(M.mem_succ _ _).mpr (.inl hi),y,hy,bad⟩)
  subst b
  exact ne ((h x hx).trans (k x hx).symm)

theorem recursive_rows (ho : M.Ordinal I) (X f : M.obj) :
    ∃ r, ∀ i, M.mem i I → StepRow M X f r i := by
  obtain ⟨R,hR⟩ := M.relate I X (push X (M.env f))
    (fun t => ∃ s, RunTo M (t 2) (t 3) s (t 0) ∧ M.atPair s (t 0) (t 1))
    (by apply D.some; apply D.both; apply dRunTo; apply D.atPair)
  change M.Rel I X R (fun j z => ∃ s, RunTo M X f s j ∧ M.atPair s j z) at hR
  have compatible (i) (hi : M.mem i I) (s) (hs : RunTo M X f s i) (z) (hz : M.mem z X) :
      M.atPair R i z ↔ M.atPair s i z := by
    rw [hR.2 i z hi hz]
    exact ⟨fun ⟨_,h,e⟩ => (agree_rows (ord_mem (M := M) ho hi) h hs z hz).mp e,
      fun h => ⟨s,hs,h⟩⟩
  refine ⟨R,?_⟩
  obtain ⟨B,hB⟩ := M.cut I (push X (push f (M.env R)))
    (fun t => ¬StepRow M (t 1) (t 2) (t 3) (t 0)) (by apply D.neg; apply dStepRow)
  change ∀ i, M.mem i B ↔ M.mem i I ∧ ¬StepRow M X f R i at hB
  intro l hl
  by_contra bad
  obtain ⟨i,hi,hmin⟩ := M.laws.foundation _ (nonempty_set (M := M) ((hB l).mpr ⟨hl,bad⟩))
  obtain ⟨hit,no⟩ := (hB i).mp hi
  obtain ⟨A,hA⟩ := make_prefix M X R i
  obtain ⟨s,hs⟩ := M.relate I X (push i (push R (push f (M.env A))))
    (fun t => (t 0 = t 2 ∧ MulAt M (t 4) (t 2) (t 5) (t 1)) ∨
      (¬ t 0 = t 2) ∧ M.atPair (t 3) (t 0) (t 1))
    (by unfold MulAt; sets16410)
  change M.Rel I X s (fun j z => (j = i ∧ MulAt M f i A z) ∨ (¬j = i) ∧ M.atPair R j z) at hs
  have same (j) (hj : M.mem j i) (z) (hz : M.mem z X) : M.atPair R j z ↔ M.atPair s j z := by
    have ne : j ≠ i := fun e => not_self M i (e ▸ hj)
    rw [hs.2 _ _ (ho.1 _ hit _ hj) hz]
    exact ⟨fun h => .inr ⟨ne,h⟩,fun h => h.elim (fun g => (ne g.1).elim) And.right⟩
  have self (z) (hz : M.mem z X) : M.atPair s i z ↔ MulAt M f i A z := by
    rw [hs.2 _ _ hit hz]
    exact ⟨fun h => h.elim And.right (fun x => (x.1 rfl).elim),fun h => .inl ⟨rfl,h⟩⟩
  have run : RunTo M X f s i := by
    obtain ⟨D,hD⟩ := make_prefix M X s i
    obtain rfl := agree_prefix hA hD same
    refine ⟨⟨A,hD,self⟩,?_⟩
    intro j hj
    have old : StepRow M X f R j := Classical.byContradiction
      fun hn => hmin _ hj ((hB _).mpr ⟨ho.1 _ hit _ hj,hn⟩)
    obtain ⟨Y,hY,v⟩ := old
    obtain ⟨Z,hZ⟩ := make_prefix M X s j
    obtain rfl := agree_prefix hY hZ (fun q hq => same q (ho.2.1 _ hit _ hj _ hq))
    exact ⟨Y,hZ,fun z hz => (same j hj z hz).symm.trans (v z hz)⟩
  exact no ⟨A,hA,fun z hz => (compatible _ hit s run z hz).trans (self z hz)⟩

end IU16410.Spectrum
