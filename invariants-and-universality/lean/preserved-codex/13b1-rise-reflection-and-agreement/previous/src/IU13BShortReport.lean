import IU13BShortSyntax

namespace IU13B.ModelBT.Wadge.Projective.Short
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U r K f b z p q x y u v : M.obj}
set_option maxHeartbeats 1200000

open Candidate

variable {w E : M.obj} {θ ψ : Formula} {yes : Bool}

/-- The positive direction of the countable-candidate test for the
actual forcing query. The graph, filter test and Borel reading in this
statement all refer to one tuple. -/
theorem necessary (code : Compiles M yes ψ) (hw : real M w) (hx : real M x) (hy : real M y)
    (schema : θ.holds M.mem (data M C E r K f U b x y w)) (h : Can M yes C E r K f U b x y) :
    Reports M θ ψ x y w :=
  (reports_iff _ _ _ _ _ _).mpr (Down.downward _ hw hx hy (asserts code schema h))

theorem report_matrix (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (sigma : Generated M (M.power M.omega) T C) (θ ψ : Formula) (hw : real M w) :
    ∃ S, OpenMatrix M S ∧ ∀ x y, real M x → real M y →
      (Reports M θ ψ x y w ↔ ∃ a, M.Map a M.omega M.omega ∧
        ∀ b, M.Map b M.omega M.omega → matrix M S x y a b) := by
  obtain ⟨S,o,t⟩ := projective top sigma (sentence θ ψ) hw
  exact ⟨S,o,fun x y hx hy => (reports_iff _ _ _ _ _ _).trans (t _ _ hx hy)⟩

/-- If a shortened trace fails to give one of the two definitions,
there is an actual false positive in a countable transitive candidate.
This is an obstruction theorem, with no assumption of upward transfer. -/
theorem obstruction [Countable M.obj] (tr : Trace L A f U z p) (rd : Reads L r K b z p q)
    (fr : Free L f q D) (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (sigma : Generated M (M.power M.omega) T C)
    (prod : M.Product (M.power M.omega) (M.power M.omega) X)
    (sec : Sections M (M.power M.omega) C A) (co : complement M X A Q)
    (sm : M.AtMost D M.omega) (sub : M.sub D (M.power M.omega))
    (hw : real M w) (schema : ∀ x y, real M x → real M y →
      θ.holds M.mem (data M L.carrier L.edges r K f U b x y w))
    (fail : ¬(SigmaTwo M A ∧ SigmaTwo M Q)) :
    ∃ yes ψ x y, Compiles M yes ψ ∧ real M x ∧ real M y ∧ Reports M θ ψ x y w ∧
      ¬∃ G, ∃ g : Generic P G, Ask L g yes r K f U b x y := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply signed_definitions L tr rd fr top sigma prod sec co sm sub
  intro pol
  obtain ⟨φ,c⟩ := compiler M pol
  obtain ⟨S,o,t⟩ := report_matrix top sigma θ φ hw
  refine ⟨S,o,?_⟩
  intro a d ha hd
  refine Iff.trans ⟨necessary c hw ha hd (schema _ _ ha hd),?_⟩ (t a d ha hd)
  intro m
  apply (can_iff L _ _ _ _ _ _ _ _).mpr
  exact Classical.byContradiction fun n => no ⟨pol,φ,a,d,c,ha,hd,m,n⟩

end IU13B.ModelBT.Wadge.Projective.Short
