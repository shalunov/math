import IU225Principal
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {A B : ListCode M} {U d F : M.obj}

/-- Three kinds of internal tests on the same fair tape. -/
def Ordered (A : ListCode M) (T : M.obj) (r : Real M) :=
  ∀ a, Draw A r a → M.mem a T
def Event (A : ListCode M) (E : M.obj) (r : Real M) :=
  ∀ a, Draw A r a → M.mem (orbitOf A a) E
def Pull (A : ListCode M) (F E : M.obj) (r : Real M) :=
  ∀ a, Draw A r a → M.mem (read M F (orbitOf A a)) E
def Joined (A B : ListCode M) (U d T : M.obj) (r : Real M) :=
  ∀ a, Draw A r a → ∀ b, Exact B b → Decodes B U d a b → M.mem b T

def Coded (P : Real M → Prop) := ∃ s, ∀ r : Real M, M.mem r.v s ↔ P r
theorem coded {P : Real M → Prop} (h : D (base M) fun x => P (view M x)) : Coded P := by
  obtain ⟨s,e⟩ := sep (M.power M.omega) h
  exact ⟨s,fun r => by rw [e,view_eq,and_iff_right ((M.power_spec _ _).mpr r.sub)]⟩

syntax "evt" : tactic
macro_rules
 | `(tactic| evt) => `(tactic| repeat' first
     | with_reducible apply drawD | with_reducible apply orbitV
     | with_reducible apply decodesD | with_reducible apply exactD | wstep)

theorem event_codes (A B : ListCode M) (U d T F E : M.obj) :
    Coded (Ordered B T) ∧ Coded (Event B E) ∧ Coded (Pull A F E) ∧
    Coded (Joined A B U d T) := by
  refine ⟨coded ?_,coded ?_,coded ?_,coded ?_⟩
  · unfold Ordered; evt
  · unfold Event; evt
  · unfold Pull; evt
  · unfold Joined; evt

/-- Push from the source A to the target B, tested on every model set. -/
def Pushes (A B : ListCode M) (F : M.obj) :=
  ∀ E : M.obj, Full (Pull A F E) ↔ Full (Event B E)
def RKImage (A B : ListCode M) := ∃ F, Arrow A B F ∧ Pushes A B F

/-- No equivariance or quotient assertion in this independent law input.
The indexing map specifies disjoint, nonempty internally finite fibres. -/
def ProductTransport (A B : ListCode M) :=
  ∀ U d : M.obj,
    (∀ i : N M, Has U i → A.Pos i) →
    (∀ i : N M, Has U i → B.Pos (val M d i)) →
    (∀ i : N M, Has U i → Legal A B (lo i) (lo (val M d i))) →
    (∀ y, B.Pos y → ∃ i, Fibre U d y i) →
    (∀ y, B.Pos y → Small (Fibre U d y)) →
    ∀ T : M.obj, Full (Joined A B U d T) ↔ Full (Ordered B T)

/-- Only the compact forward projection for the principal auxiliary,
prior to eliminating any unmarked coordinates. -/
def PrincipalExtraction (A B : ListCode M) :=
  ∀ F, Arrow A B F → Pushes A B F → ∃ U K d, Marked A B U K d

theorem Match.pushes (h : Match A B U d) (law : ProductTransport A B)
    (spec : ∀ a b, Rows A a → Decodes B U d a b →
      read M F (orbitOf A a) = orbitOf B b) : Pushes A B F := by
  intro E
  obtain ⟨T,t⟩ := pullOrbit B E
  have input : Full (Pull A F E) ↔ Full (Joined A B U d T) := by
    apply full_congr; intro r
    constructor
    · intro p a u b e v
      apply (t b e v.rows).mpr
      rw [← spec a b u.rows v]
      exact p a u
    · intro p a u
      obtain ⟨b,e,v⟩ := normalizedDecode h u.rows
      rw [spec a b u.rows v]
      exact (t b e v.rows).mp (p a u b e v)
  have output : Full (Ordered B T) ↔ Full (Event B E) := by
    apply full_congr; intro r
    exact ⟨fun p b v => (t b v.1 v.rows).mp (p b v),
      fun p b v => (t b v.1 v.rows).mpr (p b v)⟩
  exact input.trans ((law U d h.sub h.maps h.legal h.onto h.finite T).trans output)

theorem sufficient (law : ProductTransport A B) (w : Plan M) (h : Weights A B w) :
    RKImage A B := by
  obtain ⟨_,_,t⟩ := h.allocate
  obtain ⟨F,v,k⟩ := receiver t
  exact ⟨F,v,t.pushes law k⟩

theorem necessary (m : Marginal B) (e : PrincipalExtraction A B) (h : RKImage A B) :
    ∃ w, Weights A B w := by
  obtain ⟨F,v,k⟩ := h
  obtain ⟨_,_,_,t⟩ := e F v k
  exact (t.finish m).extract

theorem iff_of_inputs (m : Marginal B) (e : PrincipalExtraction A B)
    (p : ProductTransport A B) : RKImage A B ↔ ∃ w, Weights A B w :=
  ⟨necessary m e,fun ⟨w,h⟩ => sufficient p w h⟩

/-- The whole corollary, as a proposition only. The three independent
inputs below are the remaining assembly obligations. -/
def Printed225 (M : Model.{u}) : Prop :=
  AD M → ∀ A B : ListCode M,
    (∃ F, Arrow A B F ∧ ∀ E : M.obj, Full (Pull A F E) ↔ Full (Event B E)) ↔
    ∃ w : Plan M, Weights A B w

theorem conditional225 (M : Model.{u})
    (m : AD M → ∀ B : ListCode M, Marginal B)
    (e : AD M → ∀ A B : ListCode M, PrincipalExtraction A B)
    (p : AD M → ∀ A B : ListCode M, ProductTransport A B) :
    Printed225 M :=
  fun ad A B => iff_of_inputs (m ad B) (e ad A B) (p ad A B)
end IU225
