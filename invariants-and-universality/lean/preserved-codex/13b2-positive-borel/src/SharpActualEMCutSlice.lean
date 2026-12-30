import SharpActualEMMarkedCandidate
import SharpActualEMInternalPrefix
import SharpActualEMAssignmentBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B i j U W O Q C E S D F T K d e b : V.obj}

/-- The literal set of true pairs of internal codes and assignments into K. -/
def sharpEMCutSlice (V : ZFCModel.{0}) (B K i d : V.obj) :=
  ∃ U O C E S A, sharpEMCutFrame V B i U O C E S ∧ V.sub K U ∧
    (∀ g, V.mem g A ↔ V.Map g V.omega K) ∧ V.Rel C A d (V.atPair S)

theorem sharp_actual_em_uniform_slice (b k i d : Nat) :
    sharpEMUniform (fun V s => sharpEMCutSlice V (s b) (s k) (s i) (s d)) := by
  have stock (a u : Nat) :
      sharpEMUniform (fun V s => ∀ g, V.mem g (s a) ↔ V.Map g V.omega (s u)) := by
    have h : sharpEMUniform (fun V s => ∃ o, o = V.omega ∧
        ∀ g, V.mem g (s a) ↔ V.Map g o (s u)) := by
      repeat first | apply sharpEMUniform.uni_em_ticket_omega_def
                   | apply sharpEMUniform.atom | apply sharpEMUniform.graph
                   | apply sharpEMUniform.both | apply sharpEMUniform.iff
                   | apply sharpEMUniform.some | apply sharpEMUniform.every
    exact h.congr fun _ _ => ⟨fun ⟨_,rfl,g⟩ => g,fun g => ⟨_,rfl,g⟩⟩
  unfold sharpEMCutSlice Rel
  repeat first | apply sharp_actual_em_uniform_cut_frame | apply stock
               | apply sharpEMUniform.sub | apply sharpEMUniform.atom | apply sharpEMUniform.atPair
               | apply sharpEMUniform.orderedEq | apply sharpEMUniform.imp | apply sharpEMUniform.both
               | apply sharpEMUniform.iff | apply sharpEMUniform.some | apply sharpEMUniform.every

theorem sharp_actual_em_cut_unique
    (l : sharpEMCutFrame V B i U O C E S) (r : sharpEMCutFrame V B i W Q D F T) :
    U = W ∧ O = Q ∧ C = D ∧ E = F ∧ S = T := by
  obtain ⟨rfl,rfl⟩ := sharp_actual_em_canonical_unique l.1.1 l.1.2 r.1.2
  obtain ⟨_,_,syn,full,rfl,rfl,rfl⟩ := l.2
  obtain ⟨_,_,syn',full',rfl,rfl,rfl⟩ := r.2
  exact ⟨rfl,rfl,sharp_actual_em_ticket_frames syn syn' full full'⟩

theorem sharp_actual_em_cut_stock (f : sharpEMCutFrame V B i U O C E S) :
    ∀ g, V.mem g E ↔ V.Map g V.omega U := by
  obtain ⟨_,_,_,full,_,rfl,_⟩ := f.2
  exact full

theorem sharp_actual_em_cut_sub (f : sharpEMCutFrame V B i U O C E S)
    (h : sharpEMCutFrame V B j W Q D F T) (ij : V.mem i j) : V.sub U W :=
  (sharp_actual_em_canonical_prior f.1.1 h.1.1 ((V.mem_succ _ _).mpr (.inl ij)) f.1.2 h.1.2).1

theorem sharp_actual_em_cut_at (B : V.obj) (oi : V.Ordinal i) :
    ∃ U O C E S, sharpEMCutFrame V B i U O C E S := by
  obtain ⟨F,h⟩ := sharp_actual_marked_history_base V B i oi
  have l : relativeLast V (sharpMarkedDefBase V B) i (V.app F i) := by
    refine ⟨F,h,?_⟩
    obtain ⟨_,_,rfl,m,_⟩ := h
    exact (m.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2
  obtain ⟨_,_,_,_,q,_⟩ := sharp_actual_em_cut_frame oi l
  exact ⟨_,_,_,_,_,q⟩

theorem sharp_actual_em_slice_at (f : sharpEMCutFrame V B i U O C E S) (sub : V.sub K U) :
    ∃ d, sharpEMCutSlice V B K i d := by
  obtain ⟨A,a⟩ := V.map_space V.omega K
  obtain ⟨d,r⟩ := V.relate C A (V.env S) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  exact ⟨d,U,O,C,E,S,A,f,sub,a,r⟩

theorem sharp_actual_em_slice_read (f : sharpEMCutFrame V B i U O C E S)
    (q : sharpEMCutSlice V B K i d) :
    V.sub K U ∧ ∀ c g, V.mem c C → V.Map g V.omega K → (V.atPair d c g ↔ V.atPair S c g) := by
  obtain ⟨_,_,_,_,_,A,h,sub,stock,r⟩ := q
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique f h
  exact ⟨sub,fun c g cc gm => r.2 _ _ cc ((stock _).mpr gm)⟩

theorem sharp_actual_em_slice_pool (V : ZFCModel.{0}) (K : V.obj) :
    ∃ X, ∀ B i d, sharpEMCutSlice V B K i d → V.mem d X := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨A,aa⟩ := V.map_space V.omega K
  obtain ⟨Y,yy⟩ := V.cartesian G.C A
  refine ⟨V.power Y,?_⟩
  rintro B i d ⟨_,_,_,_,_,_,f,_,s,r⟩
  apply (V.laws.power_spec _ _).mpr
  intro z zd
  obtain ⟨c,g,cc,ga,rfl⟩ := r.1 _ zd
  exact (yy _).mpr ⟨c,g,sharp_actual_em_internal_frame_codes G f.2 ▸ cc,(aa _).mpr ((s _).mp ga),rfl⟩

theorem sharp_actual_em_slice_agreement (f : sharpEMCutFrame V B i U O C E S)
    (h : sharpEMCutFrame V B j W Q D F T)
    (q : sharpEMCutSlice V B K i d) (r : sharpEMCutSlice V B K j d) :
    ∀ c g, V.mem c C → V.Map g V.omega K → (V.atPair S c g ↔ V.atPair T c g) := by
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  have eq := (sharp_actual_em_internal_frame_codes G f.2).trans (sharp_actual_em_internal_frame_codes G h.2).symm
  exact fun c g cc gm => ((sharp_actual_em_slice_read f q).2 c g cc gm).symm.trans
    ((sharp_actual_em_slice_read h r).2 c g (eq ▸ cc) gm)
end IU13B2.Dyadic.InternalTree.Loom
