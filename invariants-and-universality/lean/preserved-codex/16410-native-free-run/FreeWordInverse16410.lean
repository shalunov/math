import FreeWordSigned16410

/-! Inserting a letter and then its genuine opposite restores every
actual reduced stack. No multiplication of completed group words. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

namespace IU16410.FreeWord
open ZFCModel
variable {M : ZFCModel.{0}}

theorem step_opposite {A S opp a w v u : M.obj} (P : Signed M A S opp) (ha : M.mem a S)
    (W : Code M S M.omega opp w) (V : Code M S M.omega opp v)
    (U : Code M S M.omega opp u) (add : Step M opp w a v)
    (undo : Step M opp v (M.app opp a) u) : u = w := by
  apply step_unique V U W undo
  obtain ⟨n,f,rfl,_,F,red⟩ := W
  obtain ⟨j,g,rfl,_,_,_⟩ := V
  apply step_read.mpr
  rcases step_read.mp add with ⟨eq,pre,b,pb,ba⟩|⟨eq,pre,last,_⟩
  · have hB := (pair_domain F pb).2
    have flipB : M.app opp b = a := map_at P.map ba
    have flipA : M.app opp a = b := by rw [← flipB,P.involutive b hB]
    have no : ¬CanCancel M opp j g (M.app opp a) := by
      rintro ⟨i,c,e,pc,cb⟩
      exact red i j c b e (pre _ _ pc) pb (flipA ▸ cb)
    exact .inr ⟨eq,pre,flipA.symm ▸ pb,no⟩
  · exact .inl ⟨eq,pre,a,last,(P.map.2 _ ha).2⟩

/-- The opposite-letter pair has a genuine transition through an
actual intermediate stack, on every supplied reduced stack. -/
theorem inverse_pair_exists {A S opp a w : M.obj} (P : Signed M A S opp) (ha : M.mem a S)
    (W : Code M S M.omega opp w) :
    ∃ v, Code M S M.omega opp v ∧ Step M opp w a v ∧ Step M opp v (M.app opp a) w := by
  obtain ⟨v,V,add⟩ := step_exists W ha
  obtain ⟨u,U,undo⟩ := step_exists V (P.map.2 _ ha).1
  exact ⟨v,V,add,step_opposite P ha W V U add undo ▸ undo⟩

end IU16410.FreeWord
