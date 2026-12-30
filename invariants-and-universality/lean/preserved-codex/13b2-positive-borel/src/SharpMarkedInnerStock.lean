import SharpMarkedImageFiniteMaps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

theorem sharp_inner_bounded_separation (Z : SharpActualInnerZF V I)
    {U : V.obj} (uc : I U) (f : SharpBoundedFormula) (s : Nat → V.obj) (sc : ∀ n, I (s n)) :
    ∃ Y, I Y ∧ ∀ z, V.mem z Y ↔ V.mem z U ∧ f.sat V (push z s) := by
  obtain ⟨Y,yc,ry⟩ := Z.sep U uc s sc f.compile
  exact ⟨Y,yc,fun z => (ry z).trans (and_congr_right fun h =>
    f.absolute I Z.transitive _ (fun n => by
      cases n with | zero => exact Z.transitive _ _ uc h | succ n => exact sc n))⟩

theorem sharp_inner_product (Z : SharpActualInnerZF V I) {A B : V.obj}
    (ac : I A) (bc : I B) : ∃ X, I X ∧ V.Product A B X := by
  let U := V.sUnion (V.pair A B)
  have uc : I U := Z.union _ (Z.pair _ _ ac bc)
  obtain ⟨P,pc,rP⟩ := Z.power U uc
  obtain ⟨Q,qc,rQ⟩ := Z.power P pc
  let w := push A (V.env B)
  have wc (i : Nat) : I (w i) := by cases i with | zero => exact ac | succ i => exact bc
  obtain ⟨X,xc,rX⟩ := sharp_inner_bounded_separation Z qc sharpBProduct w wc
  refine ⟨X,xc,fun z => ?_⟩
  rw [rX,sharp_bproduct_sat]
  constructor
  · exact And.right
  · rintro ⟨a,b,aA,bB,rfl⟩
    have a' := Z.transitive _ _ ac aA
    have b' := Z.transitive _ _ bc bB
    have aU : V.mem a U := (V.laws.union_spec _ _).mpr ⟨A,(V.laws.pair_spec _ _ _).mpr (.inl rfl),aA⟩
    have bU : V.mem b U := (V.laws.union_spec _ _).mpr ⟨B,(V.laws.pair_spec _ _ _).mpr (.inr rfl),bB⟩
    have zQ : V.mem (V.ordered a b) Q := by
      apply (rQ _).mpr
      refine ⟨Z.pair _ _ (Z.pair _ _ a' a') (Z.pair _ _ a' b'),?_⟩
      change V.sub (V.pair (V.singleton a) (V.pair a b)) P
      intro x xz
      rcases (V.laws.pair_spec _ _ _).mp xz with rfl|rfl
      · exact (rP _).mpr ⟨Z.pair _ _ a' a',fun y hy =>
          (((V.laws.pair_spec _ _ _).mp hy).elim id id).symm ▸ aU⟩
      · exact (rP _).mpr ⟨Z.pair _ _ a' b',fun y hy =>
          ((V.laws.pair_spec _ _ _).mp hy).elim (fun e => e.symm ▸ aU) (fun e => e.symm ▸ bU)⟩
    exact ⟨zQ,a,b,aA,bB,rfl⟩

theorem sharp_inner_map_space (Z : SharpActualInnerZF V I) {A B : V.obj}
    (ac : I A) (bc : I B) :
    ∃ X, I X ∧ ∀ f, V.mem f X ↔ I f ∧ V.Map f A B := by
  obtain ⟨P,pc,rP⟩ := sharp_inner_product Z ac bc
  obtain ⟨Q,qc,rQ⟩ := Z.power P pc
  let w := push A (V.env B)
  have wc (i : Nat) : I (w i) := by cases i with | zero => exact ac | succ i => exact bc
  obtain ⟨X,xc,rX⟩ := sharp_inner_bounded_separation Z qc (sharpBMap 0 1 2) w wc
  refine ⟨X,xc,fun f => ?_⟩
  rw [rX,rQ,sharp_bmap_sat]
  exact ⟨fun ⟨⟨fc,_⟩,m⟩ => ⟨fc,m⟩,fun ⟨fc,m⟩ =>
    ⟨⟨fc,fun z zf => by
      obtain ⟨a,aa,rfl⟩ := m.1 _ zf
      exact (rP _).mpr ⟨a,_,aa,(m.2 _ aa).1,rfl⟩⟩,m⟩⟩

def sharpBPadRow : SharpBoundedFormula :=
  .someMem 1 (.someMem 3 ((sharpBOrdered 2 1 0).and
    (((SharpBoundedFormula.mem 1 5).and (sharpBAtPair 7 1 0)).or
      ((SharpBoundedFormula.mem 1 5).not.and (.eq 0 6)))))

theorem sharp_inner_pad (Z : SharpActualInnerZF V I) {U n f z : V.obj}
    (uc : I U) (fc : I f) (hz : V.mem z U) (hn : V.mem n V.omega) (mf : V.Map f n U) :
    ∃ r, I r ∧ V.Map r V.omega U ∧ sharpAssignmentAgree V n f r := by
  have oc := Z.ordinals _ V.omega_ord
  have nc := Z.ordinals _ (ord_mem V.omega_ord hn)
  have zc := Z.transitive _ _ uc hz
  obtain ⟨P,pc,pr⟩ := sharp_inner_product Z oc uc
  let w := push V.omega (push U (push n (push z (V.env f))))
  have wc (i : Nat) : I (w i) := by
    rcases i with _|_|_|_|i
    · exact oc
    · exact uc
    · exact nc
    · exact zc
    · exact fc
  obtain ⟨r,rc,hr⟩ := sharp_inner_bounded_separation Z pc sharpBPadRow w wc
  have eq (t : V.obj) : V.mem t r ↔ ∃ i y, V.mem i V.omega ∧ V.mem y U ∧
      t = V.ordered i y ∧ ((V.mem i n ∧ V.atPair f i y) ∨ (¬ V.mem i n ∧ y = z)) := by
    rw [hr]
    have one : sharpBPadRow.sat V (push t w) ↔ ∃ i y, V.mem i V.omega ∧ V.mem y U ∧
        t = V.ordered i y ∧ ((V.mem i n ∧ V.atPair f i y) ∨ (¬ V.mem i n ∧ y = z)) := by
      unfold sharpBPadRow
      simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,sharp_bordered_sat,
        SharpBoundedFormula.sat_or,sharp_bat_pair_sat,SharpBoundedFormula.sat,SharpBoundedFormula.not]
      exact ⟨fun ⟨i,hi,y,yu,e,h⟩ => ⟨i,y,hi,yu,e,h⟩,
        fun ⟨i,y,hi,yu,e,h⟩ => ⟨i,hi,y,yu,e,h⟩⟩
    rw [one]
    exact ⟨And.right,fun ⟨i,y,ih,yu,e,h⟩ => ⟨(pr _).mpr ⟨i,y,ih,yu,e⟩,i,y,ih,yu,e,h⟩⟩
  obtain ⟨F,rel⟩ := V.relate V.omega U (push n (push z (V.env f)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 4) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 3)) (by int16410)
  change V.Rel V.omega U F (fun i y => (V.mem i n ∧ V.atPair f i y) ∨ (¬ V.mem i n ∧ y = z)) at rel
  have same : r = F := V.laws.ext _ _ fun t => (eq t).trans
    ⟨fun h => by obtain ⟨i,y,hi,hy,e,h⟩ := h; exact e.symm ▸ (rel.2 i y hi hy).mpr h,
      fun h => by
        obtain ⟨i,y,hi,hy,e⟩ := rel.1 _ h
        have edge : V.mem (V.ordered i y) F := e ▸ h
        exact ⟨i,y,hi,hy,e,(rel.2 _ _ hi hy).mp edge⟩⟩
  obtain ⟨mr,_⟩ := rel.map (fun i _ => by
    by_cases hi : V.mem i n
    · refine ⟨_,(mf.2 i hi).1,.inl ⟨hi,(mf.2 i hi).2⟩,?_⟩
      rintro y _ (⟨_,e⟩|⟨no,_⟩)
      · exact (map_at mf e).symm
      · exact (no hi).elim
    · refine ⟨z,hz,.inr ⟨hi,rfl⟩,?_⟩
      rintro y _ (⟨k,_⟩|⟨_,e⟩)
      · exact (hi k).elim
      · exact e)
  refine ⟨F,same ▸ rc,mr,?_⟩
  intro i y hi
  have hi' := V.omega_ord.1 n hn i hi
  exact ⟨fun e => (rel.2 i y hi' (pair_domain mf e).2).mpr (.inl ⟨hi,e⟩),
    fun e => ((rel.2 i y hi' (pair_domain mr e).2).mp e).elim And.right (fun h => (h.1 hi).elim)⟩

end IU13B2.Dyadic.InternalTree.Loom
