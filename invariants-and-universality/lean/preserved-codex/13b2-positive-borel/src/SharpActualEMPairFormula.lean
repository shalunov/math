import SharpActualEMPairCollision

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The comparison level and both evaluations are quantified internally.
Only the mark, the height and the two points are parameters. -/
def sharpEMPairTest (V : ZFCModel.{0}) (A b i j : V.obj) : Prop :=
  ∃ K O C E S d, sharpEMCutFrame V A b K O C E S ∧
    sharpEMCutSlice V A K i d ∧ sharpEMCutSlice V A K j d

theorem sharp_actual_em_uniform_pair_test (a b i j : Nat) :
    sharpEMUniform (fun V s => sharpEMPairTest V (s a) (s b) (s i) (s j)) := by
  unfold sharpEMPairTest
  repeat first | apply sharp_actual_em_uniform_cut_frame | apply sharp_actual_em_uniform_slice
               | apply sharpEMUniform.both | apply sharpEMUniform.some

/-- A fixed ordinary membership formula with slots 0,1,2,3 for A,b,i,j. -/
noncomputable def sharpEMPairFormula : Formula :=
  Classical.choose (sharp_actual_em_uniform_pair_test 0 1 2 3)

theorem sharp_actual_em_pair_formula_holds (V : ZFCModel.{0}) (s : Nat → V.obj) :
    sharpEMPairFormula.holds V.mem s ↔ sharpEMPairTest V (s 0) (s 1) (s 2) (s 3) :=
  Classical.choose_spec (sharp_actual_em_uniform_pair_test 0 1 2 3) V s

theorem sharp_actual_em_class_sat_full (V : ZFCModel.{0}) (s : Nat → V.obj) (p : Formula) :
    sharpClassSat V.mem (fun _ => True) s p ↔ p.holds V.mem s := by
  induction p generalizing s with
  | eq _ _ | mem _ _ | bot => rfl
  | imp _ _ ih ih' => exact imp_congr (ih s) (ih' s)
  | all _ ih =>
    exact ⟨fun f x => (ih (push x s)).mp (f x trivial),fun f x _ => (ih (push x s)).mpr (f x)⟩

theorem sharp_actual_em_pair_formula_sat (V : ZFCModel.{0}) (s : Nat → V.obj) :
    sharpClassSat V.mem (fun _ => True) s sharpEMPairFormula ↔
      sharpEMPairTest V (s 0) (s 1) (s 2) (s 3) :=
  (sharp_actual_em_class_sat_full V s _).trans (sharp_actual_em_pair_formula_holds V s)

theorem sharp_actual_em_pair_test_formula :
    ∃ φ : Formula, ∀ (V : ZFCModel.{0}) (A b i j : V.obj) (s : Nat → V.obj),
      sharpClassSat V.mem (fun _ => True) (push A (push b (push i (push j s)))) φ ↔
        sharpEMPairTest V A b i j :=
  ⟨sharpEMPairFormula,fun V A b i j s =>
    sharp_actual_em_pair_formula_sat V (push A (push b (push i (push j s))))⟩

variable {V : ZFCModel.{0}} {A b h i j p q : V.obj} {I J : V.obj → Prop}

/-- The mark and height are fixed. Both pairs can be arbitrary later
increasing pairs. This statement also applies inside a proper class I. -/
theorem sharp_actual_em_good_pair_formula
    (good : goodAt V I J (fun x => x = A)) (jh : J h) (bh : V.mem b h)
    (ji : J i) (jj : J j) (jp : J p) (jq : J q)
    (ih : ¬ V.mem i h) (jh' : ¬ V.mem j h) (ph : ¬ V.mem p h) (qh : ¬ V.mem q h)
    (ij : V.mem i j) (pq : V.mem p q) (φ : Formula) :
    sharpClassSat V.mem I (push A (push b (push i (push j (V.env A))))) φ ↔
    sharpClassSat V.mem I (push A (push b (push p (push q (V.env A))))) φ := by
  let pair (x y : V.obj) (k : Fin 2) := if k.val = 0 then x else y
  have lt {x y : V.obj} (jx : J x) (jy : J y) (xh : ¬ V.mem x h) (yh : ¬ V.mem y h)
      (xy : V.mem x y) : later V J h (pair x y) := by
    constructor
    · intro k
      unfold pair
      split
      · exact ⟨jx,xh⟩
      · exact ⟨jy,yh⟩
    · intro a c ac
      have az : a.val = 0 := by omega
      have cz : c.val ≠ 0 := by omega
      simp only [pair,ite_eq_left az,ite_eq_right cz]
      exact xy
  refine good _ jh 2 _ _ (lt ji jj ih jh' ij) (lt jp jq ph qh pq) _ _ ?_ φ
  intro n
  rcases n with _|_|_|_|n
  · exact .inl ⟨rfl,.inl rfl⟩
  · exact .inl ⟨rfl,.inr bh⟩
  · exact .inr ⟨⟨0,by decide⟩,rfl,rfl⟩
  · exact .inr ⟨⟨1,by decide⟩,rfl,rfl⟩
  · exact .inl ⟨rfl,.inl rfl⟩

theorem sharp_actual_em_pair_test_good
    (good : goodAt V (fun _ => True) J (fun x => x = A)) (jh : J h) (bh : V.mem b h)
    (ji : J i) (jj : J j) (jp : J p) (jq : J q)
    (ih : ¬ V.mem i h) (jh' : ¬ V.mem j h) (ph : ¬ V.mem p h) (qh : ¬ V.mem q h)
    (ij : V.mem i j) (pq : V.mem p q) :
    sharpEMPairTest V A b i j ↔ sharpEMPairTest V A b p q :=
  (sharp_actual_em_pair_formula_sat V (push A (push b (push i (push j (V.env A)))))).symm.trans
    ((sharp_actual_em_good_pair_formula good jh bh ji jj jp jq ih jh' ph qh ij pq
      sharpEMPairFormula).trans
        (sharp_actual_em_pair_formula_sat V (push A (push b (push p (push q (V.env A)))))))

end IU13B2.Dyadic.InternalTree.Loom
