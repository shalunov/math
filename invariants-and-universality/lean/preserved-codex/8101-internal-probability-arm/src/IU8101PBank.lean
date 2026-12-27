import IU8101PPolish
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

def Supplied (M : Model.{u}) (X Dm μ : M.obj) :=
  On M M.omega μ ∧ ∀ i : N M, ChartLaw (space M (read M X i.v) (read M Dm i.v)) (read M μ i.v)

def bank (M : Model.{u}) (X Dm C μ : M.obj) :=
  tab M M.omega fun i => lifted M (read M X i) (read M Dm i) (read M C i) (read M μ i)

theorem vLift {Y d c μ : Γ → M.obj} (u : V A Y) (w : V A d) (a : V A c) (h : V A μ) :
    V A (fun t => lifted M (Y t) (d t) (c t) (μ t)) := by
  apply vTab (V.const _)
  apply V.rd h.up.up.up
  apply vPart u.up.up.up
  exact (codeV w.up.up.up.up.up a.up.up.up.up.up (V.last _)).mem (V.last A.up.up).up.up

theorem bank_spec (X Dm C μ : M.obj) :
    On M M.omega (bank M X Dm C μ) ∧ ∀ i, M.mem i M.omega →
      read M (bank M X Dm C μ) i = lifted M (read M X i) (read M Dm i) (read M C i) (read M μ i) :=
  tab_spec _ (vLift ((V.const X).rd (V.root M)) ((V.const Dm).rd (V.root M))
    ((V.const C).rd (V.root M)) ((V.const μ).rd (V.root M)))

def Rows (M : Model.{u}) (L : M.obj) :=
  On M M.omega L ∧ ∀ i : N M, BorelProbability M (read M L i.v)

variable {X Dm C R μ L : M.obj}

theorem bank_rows (p : Codes M X Dm C R) (s : Supplied M X Dm μ) :
    Rows M (bank M X Dm C μ) := by
  refine ⟨(bank_spec _ _ _ _).1,fun i => ?_⟩
  rw [(bank_spec _ _ _ _).2 _ i.ok]
  exact lifted_law (p.atCoord i) (s.2 i)

theorem Rows.coded (s : Rows M L) : CodedRowProbabilities M (ActualBorel M) L := by
  refine ⟨⟨s.1,fun i h => (mapSpace_spec _ _ _).mpr (s.2 ⟨i,h⟩).1⟩,
    native_borel_cylinder,fun i => (s.2 i).2.2.1,?_⟩
  intro i E F G _ f g e d
  have h := s.2 i
  have eq := M.ext E (TapeUnion M F G) (fun z => (e z).trans (tapeUnion_spec _ _ _).symm)
  rw [eq,probability_add_two h f g d,cutOperator_read false (h.1.2 _ f) (h.1.2 _ g)]

def joint (M : Model.{u}) (L : M.obj) := ActualMeasure M (ProductClopen M L)

theorem bank_product (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ) :
    let l := bank M X Dm C μ
    Rows M l ∧ (∀ i : N M, Native M (image M (read M X i.v) (read M Dm i.v) (read M C i.v)) ∧
      read M (read M l i.v) (image M (read M X i.v) (read M Dm i.v) (read M C i.v)) = CutOne M ∧
      ∀ E, Event (space M (read M X i.v) (read M Dm i.v)) E →
        read M (read M l i.v) (coded M (read M X i.v) (read M Dm i.v) (read M C i.v) E) =
          read M (read M μ i.v) E) ∧
    BorelProbability M (joint M l) ∧
    ∀ n : N M, ∀ x : Real M, read M (joint M l) (TapeCylinder M n x) =
      PrefixWeight M (NumberCuts M) (CutOne M) (CutOperator M true) l n x := by
  have t := bank_rows p s
  refine ⟨t,?_,actual_borel_product_probability ad t.coded⟩
  intro i
  rw [(bank_spec _ _ _ _).2 _ i.ok]
  exact ⟨image_native (p.atCoord i),lifted_image (p.atCoord i) (s.2 i),
    fun _ => lifted_coded (p.atCoord i) _⟩

end IU8101.FO.Probability
