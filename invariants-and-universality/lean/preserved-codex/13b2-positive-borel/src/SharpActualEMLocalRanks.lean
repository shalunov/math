import SharpActualEMLocalDepth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A j W Q D F T : V.obj}

/-- A single internal graph of the least eligible return heights, up to
and including the cap used to compute all of the selector rows. -/
structure SharpEMLocalRanks (G : SharpEMDecoder V) (A j W Q T R : V.obj) : Prop where
  graph : V.Map R j (V.succ j)
  strict : ∀ b, V.mem b j → V.mem b (V.app R b)
  read : ∀ b X i K, V.mem b i → V.mem i (V.succ j) →
    relativeLast V (sharpMarkedDefBase V A) b X →
    relativeLast V (sharpMarkedDefBase V A) i K →
    (sharpEMDepthRows G X K W Q T ↔ V.mem (V.app R b) (V.succ i))

private def emRankTest (V : ZFCModel.{0}) (A H C Bdy W Row b q : V.obj) : Prop :=
  V.mem b q ∧ ∀ X O M E S i K O' M' E' S',
    sharpEMCutFrame V A b X O M E S → V.mem b i → V.mem i H →
      sharpEMCutFrame V A i K O' M' E' S' →
      (sharpEMDepthTest V C Bdy X K W Row ↔ V.mem q i ∨ q = i)

private theorem emRankTestDef (a h c d w r b q : Nat) :
    sharpEMUniform (fun V s =>
      emRankTest V (s a) (s h) (s c) (s d) (s w) (s r) (s b) (s q)) := by
  unfold emRankTest
  repeat first | apply sharp_actual_em_uniform_cut_frame | apply sharp_actual_em_uniform_depth_test
               | apply sharpEMUniform.atom | apply sharpEMUniform.equal | apply sharpEMUniform.either
               | apply sharpEMUniform.both | apply sharpEMUniform.imp | apply sharpEMUniform.iff
               | apply sharpEMUniform.every

/-- The choice relation checks candidate heights against the actual terminal
graph and cut frames. The two levels may be presented by independent histories. -/
theorem sharp_actual_em_local_ranks (G : SharpEMDecoder V)
    (g : sharpEMCutFrame V A j W Q D F T) :
    ∃ R, SharpEMLocalRanks G A j W Q T R := by
  obtain ⟨_,_,_,Row,_,reader⟩ := sharp_actual_em_slice_reader G g.2
  obtain ⟨φ,sat⟩ := emRankTestDef 5 6 7 8 9 10 0 1
  obtain ⟨P,rel⟩ := V.relate j (V.succ j)
    (push A (push (V.succ j) (push G.C (push G.Bdy (push W (V.env Row))))))
    (fun s => emRankTest V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1)) ⟨φ,sat V⟩
  change V.Rel j (V.succ j) P (emRankTest V A (V.succ j) G.C G.Bdy W Row) at rel
  have total (b : V.obj) (bj : V.mem b j) :
      ∃ q, V.mem q (V.succ j) ∧ emRankTest V A (V.succ j) G.C G.Bdy W Row b q := by
    obtain ⟨X,_,_,_,_,base⟩ := sharp_actual_em_cut_at A (ord_mem g.1.1 bj)
    have level := sharp_actual_em_order_last base.1.2
    have xw := sharp_actual_em_cut_sub base g bj
    obtain ⟨q,_,bq,qs,read⟩ := sharp_actual_em_local_depth G g bj level
    refine ⟨q,qs,bq,?_⟩
    intro Y O M E S i K O' M' E' S' source bi is target
    obtain ⟨rfl,_⟩ := sharp_actual_em_cut_unique base source
    exact (sharp_actual_em_depth_test G target g is xw reader).symm.trans
      ((read _ _ bi is (sharp_actual_em_order_last target.1.2)).trans (V.mem_succ i q))
  obtain ⟨R,rm,test⟩ := select rel total
  refine ⟨R,rm,fun b bj => (test _ bj).1,?_⟩
  intro b X i K bi is level src
  have bj : V.mem b j := ((V.mem_succ _ _).mp is).elim
    (fun ij => g.1.1.1 _ ij _ bi) (fun eq => eq ▸ bi)
  obtain ⟨_,_,_,_,base,_⟩ := sharp_actual_em_cut_frame (ord_mem g.1.1 bj) level
  obtain ⟨_,_,_,_,target,_⟩ := sharp_actual_em_cut_frame
    (ord_mem (sharp_em_succ_ordinal g.1.1) is) src
  have xw := sharp_actual_em_cut_sub base g bj
  exact (sharp_actual_em_depth_test G target g is xw reader).trans
    (((test _ bj).2 _ _ _ _ _ _ _ _ _ _ _ base bi is target).trans (V.mem_succ _ _).symm)

end IU13B2.Dyadic.InternalTree.Loom
