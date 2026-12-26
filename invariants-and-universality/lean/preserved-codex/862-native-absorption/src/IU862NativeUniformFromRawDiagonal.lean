import IU862NativeRepresentedRowImage
import IU862NativeNoFree

/-! The raw representative diagonal for the actual supplied Borel law
implies the exact previously checked uniform-sections interface. The
same base works for every representative of each accepted degree. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5900000
set_option maxRecDepth 6600

def RawPullRelation (M : Model.{u}) (A : M.obj) :=
  collect M fun z => M.mem z (ProdObj M (IU882.C M) (Deg M)) ∧
    M.mem (M.ordered (degree (view M (First M z))) (Second M z)) A

theorem rawPullRelation_spec (A z : M.obj) :
    M.mem z (RawPullRelation M A) ↔ M.mem z (ProdObj M (IU882.C M) (Deg M)) ∧
      M.mem (M.ordered (degree (view M (First M z))) (Second M z)) A := by
  apply collect_spec
  exact sep _ (((V.degree (RV.view (vFirst (V.root M)))).ord (vSecond (V.root M))).mem (V.const A))

theorem rawPullRelation_sub (A : M.obj) : M.sub (RawPullRelation M A) (ProdObj M (IU882.C M) (Deg M)) :=
  fun z h => ((rawPullRelation_spec A z).mp h).1

theorem rawPullRelation_pair (A : M.obj) (r : Real M) {d : M.obj} (hd : M.mem d (Deg M)) :
    M.mem (M.ordered r.v d) (RawPullRelation M A) ↔ M.mem (M.ordered (degree r) d) A := by
  rw [rawPullRelation_spec,first_ord,second_ord,view_eq,and_iff_right
    (pair_mem ((C_spec _).mpr ⟨r,rfl⟩) hd)]

def NativeLawDiagonal (M : Model.{u}) (μ L : M.obj) :=
  ∀ A, M.sub A (ProdObj M (IU882.C M) (Deg M)) →
    ∃ (c : Real M) (E : M.obj), M.mem E (ActualBorel M) ∧ read M μ E = CutOne M ∧
    ∀ r : Real M, M.mem r.v E → ∀ y : Real M, TLe (join c r) y →
      (M.mem (M.ordered r.v (degree y)) A ↔ Big M L fun d => M.mem (M.ordered r.v d) A)

def DegreesIn (M : Model.{u}) (E : M.obj) :=
  collect M fun d => M.mem d (Deg M) ∧ ∃ r : Real M, M.mem r.v E ∧ degree r = d

theorem degreesIn_spec (E d : M.obj) :
    M.mem d (DegreesIn M E) ↔ M.mem d (Deg M) ∧ ∃ r : Real M, M.mem r.v E ∧ degree r = d :=
  collect_spec _ (sep _ (dDegreeImageOfTape E)) _

theorem degreesIn_full {μ W E : M.obj} (r : RowRepresentsDegreeLaw M μ W)
    (eb : M.mem E (ActualBorel M)) (e : read M μ E = CutOne M) : M.mem (DegreesIn M E) W := by
  apply (r _ (fun d h => ((degreesIn_spec E d).mp h).1)).mpr
  exact ⟨E,eb,e,fun x hx => (degreesIn_spec _ _).mpr ⟨(deg_spec _).mpr ⟨x,rfl⟩,x,hx,rfl⟩⟩

theorem native_uniform_sections_from_diagonal {μ W L : M.obj}
    (l : Ultra M (Deg M) L) (r : RowRepresentsDegreeLaw M μ W)
    (diag : NativeLawDiagonal M μ L) : UniformSections M W L := by
  intro A
  obtain ⟨c,E,eb,ef,law⟩ := diag (RawPullRelation M A) (rawPullRelation_sub A)
  refine ⟨c,DegreesIn M E,degreesIn_full r eb ef,?_⟩
  intro d hd x eq y t
  obtain ⟨_,r0,rE,rd⟩ := (degreesIn_spec _ _).mp hd
  have rle := ((degree_eq r0 x).mp (rd.trans eq.symm)).1
  have jle : TLe (join c r0) (join c x) := join_le (join_l c x) (rle.trans (join_r c x))
  have h := law r0 rE y (jle.trans t)
  rw [rawPullRelation_pair A r0 ((deg_spec _).mpr ⟨y,rfl⟩),rd] at h
  have hL : (Big M L fun e => M.mem (M.ordered r0.v e) (RawPullRelation M A)) ↔
      Big M L fun e => M.mem (M.ordered d e) A := by
    constructor
    · intro a
      exact l.mono a (fun e eD He => rd ▸ (rawPullRelation_pair A r0 eD).mp He)
    · intro a
      exact l.mono a (fun e eD He => (rawPullRelation_pair A r0 eD).mpr (rd.symm ▸ He))
  exact h.trans hL

theorem absorption_binary_of_native_diagonal {μ W L T : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) (w : Ultra M (Deg M) W)
    (t : TensorLaw M (Deg M) (Deg M) W L T)
    (s : Strict M (Deg M) L (Deg M) W → RowRepresentsDegreeLaw M μ W)
    (diag : NativeLawDiagonal M μ L) :
    Strict M (Deg M) L (Deg M) W ↔
      Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T :=
  absorption_iff_of_sections ad l m w t (fun f => native_uniform_sections_from_diagonal l (s f) diag)

end IU862.Native.Arithmetic
end
