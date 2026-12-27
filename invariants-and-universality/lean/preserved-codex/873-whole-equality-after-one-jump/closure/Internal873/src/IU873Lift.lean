import IU873Fair

/-! Application of internal local selection to an arbitrary degree output.
The relation is a set of pairs of real objects, not a choice of representatives. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def classGraph (I a H : M.obj) :=
  cut M (cross M (M.power M.omega) (M.power M.omega)) fun p =>
    ∃ z y : Real M, p = M.ordered z.v y.v ∧ degree y = output I a H z

theorem classGraph_spec (I a H p : M.obj) :
    M.mem p (classGraph I a H) ↔
      ∃ z y : Real M, p = M.ordered z.v y.v ∧ degree y = output I a H z := by
  unfold classGraph
  rw [mem_cut _ ?_]
  · refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨z,y,rfl,_⟩ := h
    exact in_cross ((M.power_spec _ _).mpr z.sub) ((M.power_spec _ _).mpr y.sub)
  apply D.exR; apply D.exR
  let z := (RV.view (V.last (base M))).up
  let y := RV.view (V.last (base M).up)
  exact ((V.root M).up.up.eq (z.v.ord y.v)).and
    ((V.degree y).eq ((V.const H).rd (vectorV I a z)))

theorem class_rel (I a H : M.obj) (z y : Real M) :
    Rel (classGraph I a H) z y ↔ degree y = output I a H z := by
  rw [Rel,classGraph_spec]
  refine ⟨?_,fun e => ⟨_,_,rfl,e⟩⟩
  rintro ⟨u,v,r,e⟩
  obtain ⟨t,w⟩ := op_inj (M:=M) r
  rwa [Real.ext t,Real.ext w]

theorem lift_output (ad : AD M) {I a H : M.obj}
    (h : Maps M (vectors M I) (degrees M) H) :
    ∃ G : M.obj, ∃ C E : Real M, Borel G C ∧ Small E ∧
      (∀ z y, ¬AllOpen E z → Reads C z y → degree y = output I a H z) ∧
      Fair M (fun z => ∀ y, Rel G z y → degree y = output I a H z) := by
  have typed : Typed M (classGraph I a H) := by
    intro p t
    obtain ⟨z,y,e,_⟩ := (classGraph_spec _ _ _ _).mp t
    exact ⟨z,y,e⟩
  have tot : Total M (classGraph I a H) := by
    intro z
    obtain ⟨y,e⟩ := (mem_degrees _).mp (output_mem (a:=a) h z)
    exact ⟨y,(class_rel _ _ _ _ _).mpr e.symm⟩
  obtain ⟨G,C,E,g,s,p⟩ := printed_local_selection_measure_821 M ad _ typed tot
  have good (z y) (q : ¬AllOpen E z) (v : Rel G z y) :=
    (class_rel _ _ _ _ _).mp (p z y q v)
  exact ⟨G,C,E,g,s,fun z y q r => good z y q ((read_rel g.1).mpr r),
    small_fair s (fun z q y => good z y q)⟩

theorem image_lift (ad : AD M) {I a H : M.obj} {b : Real M} (h : ImageLaw I a H b) :
    ∃ G : M.obj, ∃ C : Real M, Borel G C ∧
      Fair M (fun z => ∀ y, Rel G z y → degree y = output I a H z) ∧
      ∀ B, M.sub B (degrees M) →
        (Fair M (fun z => ∀ y, Rel G z y → M.mem (degree y) B) ↔
         Fair M (fun z => M.mem (degree (join b z)) B)) := by
  obtain ⟨G,C,_,g,_,_,t⟩ := lift_output ad (a:=a) h.1
  refine ⟨G,C,g,t,fun B u => ?_⟩
  rw [← ((image_iff _ _ _ _).mp h).2 B u]
  constructor
  · intro p
    apply fair_mono (fair_both t p)
    intro z v
    obtain ⟨y,r⟩ := g.2.1 z
    rw [← v.1 y r]
    exact v.2 y r
  · intro p
    apply fair_mono (fair_both t p)
    intro _ v y r
    rw [v.1 y r]
    exact v.2

end IU873
