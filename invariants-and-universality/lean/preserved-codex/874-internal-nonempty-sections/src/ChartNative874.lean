import ChartCyl874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}
include z

theorem native_graph (f : NativeFair B μ) :
    ∃ D, borelFamily D ∧ IU.SmallTests.Graph (coinGraph B μ) D ∧
    ∀ x y, IU.SmallTests.Get (coinGraph B μ) x y → unitCut y := by
  obtain ⟨D,C,d,p,q,_⟩ := f.2.1
  have hg : IU.SmallTests.Graph (coinGraph B μ) D :=
    ((sm_map z).mpr ((code_graph z).mp p)).1
  exact ⟨D,d,hg,fun x y h => q _ _ (hg.domain h) (sm_app.mpr h)⟩

theorem native_fine (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ) :
    Fine (coinGraph B μ) C B.omega := by
  obtain ⟨_,_,g,_⟩ := native_graph z f
  intro d hd
  let n : N B := ⟨d,hd⟩
  refine ⟨d,hd,?_⟩
  rintro s v h m t o ⟨a,e,j⟩ ⟨b,r,q⟩
  obtain rfl := z.empty_ext e
  have u : o = (1 : N B).v := B.ext o B.one (fun x => (j x).trans (z.succ_mem x _).symm)
  subst o
  obtain ⟨c,r',cu,_,l⟩ := native_word_mass (n:=n) z hc f (read_word z h m) t
  obtain rfl := g.2.2 _ _ _ r r'
  have fr : fraction (1 : N B).v n.v := by
    obtain ⟨i,j,h,g',_⟩ := cu.1 _ (app_iff.mp (sm_app.mpr q))
    obtain ⟨a1,a2⟩ := op_inj (M:=B) (ordered_iff.mp h)
    rw [← a1,← a2] at g'
    exact g'
  have d' := (l _ _ fr).mp (sm_app.mpr q)
  have v' := (cut_ratio (1 : N B) n 1 (IU821FO.pow n)).mp d'
  rw [IU862.Native.Arithmetic.one_mul,IU862.Native.Arithmetic.one_mul] at v'
  exact nlt (le_of_lt (IU892Transfer.pow_above n)) v'

theorem native_section (ad : IU874.AD B.toSets) (r : Rows B I e k)
    (hc : maps B.toSets B.omega B.two C) (hz : maps B.toSets I C Z)
    (f : NativeFair B μ) (hm : IU.SmallTests.Probability (coinGraph B μ) C B.omega)
    (q : ∀ w, B.mem w F ↔ B.mem w Z ∧ ¬ B.mem w E) :
    ∃ K U d, Closed K C B.omega ∧ B.mem d B.omega ∧ (∃ j, B.mem j d) ∧
      IU.SmallTests.PositiveAt (coinGraph B μ) K B.one d ∧ OpenEvent B.toSets C I U ∧
      (∀ x, B.mem x U ↔ B.mem x Z ∧ ¬ B.mem (gather k I e B.omega B.omega x) K) ∧
      ((∀ x, B.mem x Z → ¬ B.mem x U → B.mem x E) ∨
       (∀ x, B.mem x Z → ¬ B.mem x U → B.mem x F)) :=
  closed_section z ad r hc hz hm (native_fine z hc f) q

#print axioms native_graph
#print axioms native_fine
#print axioms native_section
end IU874.Link
