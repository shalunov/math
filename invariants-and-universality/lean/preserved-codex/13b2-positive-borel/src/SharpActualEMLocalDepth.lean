import SharpActualEMDepthRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A t W Q D F T b X : V.obj}

/-- Uniform test of every quantified row on the indicated input and return sets. -/
theorem sharp_actual_em_uniform_depth_test (c e x k w r : Nat) :
    sharpEMUniform (fun M s => sharpEMDepthTest M (s c) (s e) (s x) (s k) (s w) (s r)) := by
  have test : sharpEMUniform (fun M s => ∃ o, o = M.omega ∧
      ∀ p d a z, M.mem p (s c) → M.mem d (s c) → M.atPair (s e) p d → M.Map a o (s x) →
        z = M.ordered d a → (∀ y, M.mem y (s k) → M.atPair (s r) z y) →
        ∀ y, M.mem y (s w) → M.atPair (s r) z y) := by
    repeat first | apply sharpEMUniform.uni_em_ticket_omega_def
                 | apply sharpEMUniform.atom | apply sharpEMUniform.atPair
                 | apply sharpEMUniform.graph | apply sharpEMUniform.orderedEq
                 | apply sharpEMUniform.imp | apply sharpEMUniform.both
                 | apply sharpEMUniform.every | apply sharpEMUniform.some
  exact test.congr fun _ _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

private def emDepthAt (V : ZFCModel.{0}) (A b C Bdy X W R i : V.obj) : Prop :=
  V.mem b i ∧ ∃ K O M E S, sharpEMCutFrame V A i K O M E S ∧ sharpEMDepthTest V C Bdy X K W R

private theorem emDepthAtDef :
    sharpEMUniform (fun M s => emDepthAt M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0)) := by
  unfold emDepthAt
  repeat first | apply sharp_actual_em_uniform_cut_frame | apply sharp_actual_em_uniform_depth_test
               | apply sharpEMUniform.atom | apply sharpEMUniform.both | apply sharpEMUniform.some

/-- Separate all eligible heights through the given cap, including the
cap itself. The least height works for every actual level above it. -/
theorem sharp_actual_em_local_depth (G : SharpEMDecoder V)
    (g : sharpEMCutFrame V A t W Q D F T) (bt : V.mem b t)
    (level : relativeLast V (sharpMarkedDefBase V A) b X) :
    ∃ q, V.Ordinal q ∧ V.mem b q ∧ V.mem q (V.succ t) ∧
      ∀ i K, V.mem b i → V.mem i (V.succ t) →
        relativeLast V (sharpMarkedDefBase V A) i K →
        (sharpEMDepthRows G X K W Q T ↔ V.mem q (V.succ i)) := by
  have ot := g.1.1
  have os := sharp_em_succ_ordinal ot
  have xw := (sharp_actual_em_canonical_initial ot g.1.2 (ord_mem ot bt) (.inr bt) level).1
  obtain ⟨_,_,_,R,_,reader⟩ := sharp_actual_em_slice_reader G g.2
  obtain ⟨N,read⟩ := V.cut (V.succ t)
    (push A (push b (push G.C (push G.Bdy (push X (push W (V.env R)))))))
    (fun s => emDepthAt V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
    (emDepthAtDef.asDef V)
  change ∀ i, V.mem i N ↔ V.mem i (V.succ t) ∧ emDepthAt V A b G.C G.Bdy X W R i at read
  have ts : V.mem t (V.succ t) := (V.mem_succ _ _).mpr (.inr rfl)
  have tn : V.mem t N :=
    (read _).mpr ⟨ts,bt,W,Q,D,F,T,g,fun _ _ _ _ _ _ _ _ _ old => old⟩
  obtain ⟨q,qn,least⟩ := V.laws.foundation N (nonempty_set tn)
  obtain ⟨qs,bq,H,O,C,E,S,cut,test⟩ := (read q).mp qn
  have rows := (sharp_actual_em_depth_test G cut g qs xw reader).mpr test
  refine ⟨q,cut.1.1,bq,qs,?_⟩
  intro i K bi it lev
  obtain ⟨O',C',E',S',f,_⟩ := sharp_actual_em_cut_frame (ord_mem os it) lev
  constructor
  · intro good
    have inn : V.mem i N := (read _).mpr ⟨it,bi,K,O',C',E',S',f,
      (sharp_actual_em_depth_test G f g it xw reader).mp good⟩
    apply (V.mem_succ _ _).mpr
    rcases os.2.2 _ _ qs it with eq|qi|iq
    · exact .inr eq
    · exact .inl qi
    · exact (least _ iq inn).elim
  · intro qi
    have hk := (sharp_actual_em_canonical_prior cut.1.1 f.1.1 qi cut.1.2 f.1.2).1
    exact fun p d a y pc dc pd am bad => hk y (rows p d a y pc dc pd am bad)

end IU13B2.Dyadic.InternalTree.Loom
