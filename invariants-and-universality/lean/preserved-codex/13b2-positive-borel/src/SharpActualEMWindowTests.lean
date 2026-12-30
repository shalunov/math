import SharpActualEMJointWindow
import SharpActualEMSilverSelection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P J : V.obj → Prop}
  {A γ b d r L Y Z i F a j U O C E S x y g h : V.obj}

/-- Determine coverage from the assignment itself. Unused entries of a
surrounding tuple do not need to be on either selected block. -/
def sharpEMWindowCovers (V : ZFCModel.{0}) (A : V.obj) (J : V.obj → Prop)
    (b d Y Z i j x y g h : V.obj) : Prop :=
  J j ∧ V.mem i j ∧ V.mem x Y ∧ V.mem y Y ∧
  ∀ k, V.mem k V.omega →
    (V.app g k = V.app h k ∧ (V.app g k = A ∨ V.mem (V.app g k) b ∨
      ∃ l, V.mem l d ∧ V.app g k = V.app Z l)) ∨
    (V.app g k = x ∧ V.app h k = y)

theorem SharpEMJointWindow.domain (win : SharpEMJointWindow V A P J b d r L Y Z i F a)
    (G : SharpEMDecoder V) (f : sharpEMCutFrame V A j U O C E S)
    (gm : V.Map g V.omega U) (hm : V.Map h V.omega U)
    (cover : sharpEMWindowCovers V A J b d Y Z i j x y g h) :
    ∀ p q, V.mem p G.C → V.mem q G.C → V.atPair G.Bdy p q →
      ((∃ u, sharpEMLeastFailure V U O S q g u) ↔ ∃ v, sharpEMLeastFailure V U O S q h v) := by
  obtain ⟨jj,ij,xx,yy,vary⟩ := cover
  have step := win.change x y xx yy j U O C E S jj ij f
  exact sharp_actual_em_window_selector G f step _ _ gm hm vary

/-- An internal tuple of any length, at any selected cap. The fixed
coordinates may use any entries of Z, including nonstandard indices.
Earlier names below b and the mark stay available at every position. -/
theorem SharpEMJointWindow.selector (win : SharpEMJointWindow V A P J b d r L Y Z i F a)
    (G : SharpEMDecoder V) {l u n k s t : V.obj} (lr : V.mem l r)
    (f : sharpEMCutFrame V A (V.app F l) U O C E S)
    (ub : V.sub u b) (sx : V.mem (V.app s k) Y) (ty : V.mem (V.app t k) Y)
    (same : ∀ q, V.mem q n → q ≠ k → V.app s q = V.app t q)
    (supported : ∀ q, V.mem q n → q ≠ k → V.app s q = A ∨ V.mem (V.app s q) b ∨
      ∃ v, V.mem v d ∧ V.app s q = V.app Z v) :
    sharpEMNegativeAgreement G A u n U O S s t := by
  intro g h gm hm mv
  obtain ⟨jj,_,ij⟩ := win.caps _ lr
  refine win.domain G f gm hm (x := V.app s k) (y := V.app t k) ⟨jj,ij,sx,ty,?_⟩
  intro m mw
  rcases mv _ mw with ⟨eq,v⟩|⟨q,qn,qg,qh⟩
  · exact .inl ⟨eq,v.imp_right (fun e => .inl (ub _ e))⟩
  by_cases qk : q = k
  · subst q
    exact .inr ⟨qg.symm,qh.symm⟩
  exact .inl ⟨qg.symm.trans ((same _ qn qk).trans qh),qg ▸ supported _ qn qk⟩

end IU13B2.Dyadic.InternalTree.Loom
