import SharpActualEMSubstitute
import SharpActualEMCommonEdges
import SharpActualEMLevelFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A x y P r : V.obj} {w v : Nat → V.obj}


theorem sharpEMName.of_members (cover : ∀ U, SharpEMNameDomain V A w U → V.mem y U)
    (names : ∀ n, sharpEMName V A w (v n)) (φ : Formula)
    (defn : ∀ U, SharpEMNameDomain V A w U → ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun b => V.mem b U) (push z v) φ ↔ V.mem z y)) :
    sharpEMName V A w y := by
  obtain ⟨p,hp⟩ := sharp_actual_em_substitute_one φ names
  let r := push 0 (fun i => i+2)
  let a := sharpRename r p
  refine ⟨cover,.all (sharpFAnd (.imp (.mem 0 1) a) (.imp a (.mem 0 1))),?_⟩
  intro U dom t tu
  have read (z) (zu : V.mem z U) :
      sharpClassSat V.mem (fun b => V.mem b U) (push z (push t (V.env A)))
        (sharpFAnd (.imp (.mem 0 1) a) (.imp a (.mem 0 1))) ↔ (V.mem z t ↔ V.mem z y) := by
    have eq : push z (push t (V.env A)) ∘ r = push z (V.env A) := by
      funext i
      cases i <;> rfl
    have test : sharpClassSat V.mem (fun b => V.mem b U) (push z (push t (V.env A))) a ↔
        V.mem z y := by
      unfold a
      rw [sharp_actual_em_rename_sat,eq,hp U dom z zu,defn U dom z zu]
    rw [sharp_sat_and_class]
    exact ((and_congr (imp_congr Iff.rfl test) (imp_congr test Iff.rfl))).trans
      ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  constructor
  · intro h
    have rel (z) (zu : V.mem z U) := (read _ zu).mp (h z zu)
    exact V.laws.ext _ _ fun z => ⟨fun zt => (rel z (dom.tr _ tu _ zt)).mp zt,
      fun zy => (rel z (dom.tr _ (cover _ dom) _ zy)).mpr zy⟩
  rintro rfl z zu
  exact (read _ zu).mpr Iff.rfl

theorem sharpEMName.pair (a : sharpEMName V A w x) (b : sharpEMName V A w y) :
    sharpEMName V A w (V.pair x y) := by
  obtain ⟨φ,h⟩ := (emCommon.equal V 0 1).either (emCommon.equal V 0 2)
  let t := push x (V.env y)
  have ht (i) : sharpEMName V A w (t i) := by
    cases i
    · exact a
    · exact b
  refine .of_members (fun U d => d.cl.pair _ _ (a.1 U d) (b.1 U d)) ht φ ?_
  intro U d z zu
  rw [V.laws.pair_spec]
  apply h U d.tr
  intro i
  cases i with
  | zero => exact zu
  | succ i => exact (ht i).1 U d

theorem sharpEMName.sUnion (a : sharpEMName V A w x) :
    sharpEMName V A w (V.sUnion x) := by
  refine .of_members (fun U d => d.cl.sUnion _ (a.1 U d))
    (v := V.env x) (fun _ => a) (sharpFEx (sharpFAnd (.mem 0 2) (.mem 1 0))) ?_
  intro U d z _
  simp only [sharp_sat_exist_class,sharp_sat_and_class,V.laws.union_spec]
  exact ⟨fun ⟨t,_,tx,zt⟩ => ⟨t,tx,zt⟩,fun ⟨t,tx,zt⟩ => ⟨t,d.tr _ (a.1 U d) _ tx,tx,zt⟩⟩

theorem sharpEMName.tag (V : ZFCModel.{0}) (A : V.obj) (w : Nat → V.obj) (n : Nat) :
    sharpEMName V A w (sharpTag V n) := by
  obtain ⟨φ,h⟩ := emCommon.numeral V n 0
  refine ⟨fun _ d => d.tr _ d.omega _ (emCompiler_sharp_tag_natural V n),φ,?_⟩
  intro U d z zu
  apply h U d.tr
  intro i
  cases i
  · exact zu
  · exact d.mark

theorem sharpEMName.naturals (V : ZFCModel.{0}) (A : V.obj) (w : Nat → V.obj) :
    sharpEMName V A w V.omega :=
  ⟨fun _ d => d.omega,sharpEMOmegaFormula,
    fun _ d _ zu => sharp_actual_em_omega_formula d.tr d.omega zu _⟩

end IU13B2.Dyadic.InternalTree.Loom
