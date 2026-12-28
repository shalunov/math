import IU13BShortReport

namespace IU13B.ModelBT.Wadge.Projective.Short
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U r K f b z p q x y u v : M.obj}
set_option maxHeartbeats 1200000

open IU13B1.Large IU13B1.Reflection IU16410.ZFCModel.Bank13B2
variable {E : ZFCModel.{0}} {B β Y J Z : E.obj} {w h k : M.obj} {θ : Formula}

theorem old_complement (e : Inclusion M E)
    (prod : M.Product (M.power M.omega) (M.power M.omega) X)
    (out : E.Product (E.power E.omega) (E.power E.omega) Y)
    (co : complement M X A Q) (neg : complement E Y J Z)
    (agree : ∀ x y, real M x → real M y → (E.atPair J (e.j x) (e.j y) ↔ M.atPair A x y))
    (hx : real M x) (hy : real M y) : E.atPair Z (e.j x) (e.j y) ↔ M.atPair Q x y := by
  have o := (out _).mpr ⟨e.j x,e.j y,real_image e hx,real_image e hy,rfl⟩
  have i := (prod _).mpr ⟨x,y,hx,hy,rfl⟩
  exact (neg _).trans ((and_iff_right o).trans ((not_congr (agree x y hx hy)).trans
    ((and_iff_right i).symm.trans (co _).symm)))

/-- A failure at either sign at one given row in the final model
implies an actual spurious internal report at this stage. -/
theorem at_stage [Countable M.obj] (tr : Trace L A f U z p) (rd : Reads L r K b z p q)
    (fr : Free L f q D) (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (sigma : Generated M (M.power M.omega) T C)
    (prod : M.Product (M.power M.omega) (M.power M.omega) X)
    (sec : Sections M (M.power M.omega) C A) (co : complement M X A Q)
    (sm : M.AtMost D M.omega) (sub : M.sub D (M.power M.omega))
    (hw : real M w) (schema : ∀ x y, real M x → real M y →
      θ.holds M.mem (data M L.carrier L.edges r K f U b x y w))
    (e : Inclusion M E) (N : Numbering M k) (ph : Pairing M h) (rows : RowsAt e B β)
    (out : E.Product (E.power E.omega) (E.power E.omega) Y) (neg : complement E Y J Z)
    (agree : ∀ x y, real M x → real M y → (E.atPair J (e.j x) (e.j y) ↔ M.atPair A x y))
    (fail : ¬((∃ i, FitsStage E E.omega B (e.j h) (e.j k) J β i) ∧
      ∃ j, FitsStage E E.omega B (e.j h) (e.j k) Z β j)) :
    ∃ yes ψ x y, Compiles M yes ψ ∧ real M x ∧ real M y ∧ Reports M θ ψ x y w ∧
      ¬∃ G, ∃ g : Generic P G, Ask L g yes r K f U b x y :=
  obstruction L tr rd fr top sigma prod sec co sm sub hw schema fun defn =>
    fail ⟨stage_code e N ph rows agree defn.1,
      stage_code e N ph rows (fun _ _ => old_complement e prod out co neg agree) defn.2⟩

end IU13B.ModelBT.Wadge.Projective.Short
