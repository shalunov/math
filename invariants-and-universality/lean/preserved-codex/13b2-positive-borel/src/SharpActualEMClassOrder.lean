import SharpActualEMWordCofinal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B U W O a : V.obj}

theorem sharp_actual_em_order_last (h : sharpEMCanonicalAt V B a W O) :
    relativeLast V (sharpMarkedDefBase V B) a W := by
  obtain ⟨F,_,t,rfl,_⟩ := h
  refine ⟨F,t.levels,?_⟩
  obtain ⟨_,_,rfl,fm,_⟩ := t.levels
  exact (fm.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2

/-- A single marked level covers a given set of literal constructibles.
Apply the bounded-color argument to absence from the canonical hierarchy.
For any individual x that absence ends at its first appearance. -/
theorem sharp_actual_em_bounded_class (sub : ∀ x, V.mem x U → sharpLiteralConstructible V B x) :
    ∃ a W O, V.Ordinal a ∧ sharpEMCanonicalAt V B a W O ∧ V.sub U W := by
  let P (x i : V.obj) := ∃ W O, (V.Ordinal i ∧ sharpEMCanonicalAt V B i W O) ∧ ¬ V.mem x W
  have pd : ∃ (φ : Formula) (s : Nat → V.obj), ∀ x i, φ.holds V.mem (push i (push x s)) ↔ P x i := by
    have u : sharpEMUniform (fun M r => ∃ W O, (M.Ordinal (r 0) ∧
        sharpEMCanonicalAt M (r 2) (r 0) W O) ∧ ¬ M.mem (r 1) W) := by
      repeat first | apply sharpEMUniform.canonicalAt | apply sharpEMUniform.atom
                   | apply sharpEMUniform.neg | apply sharpEMUniform.both | apply sharpEMUniform.some
    obtain ⟨φ,spec⟩ := u
    exact ⟨φ,V.env B,fun x i => spec V (push i (push x (V.env B)))⟩
  obtain ⟨k,ok,bound⟩ := sharp_actual_em_pigeonhole_bound U pd
  have oa := sharp_em_succ_ordinal ok
  obtain ⟨F,t⟩ := sharp_actual_marked_history_base V B (V.succ k) oa
  have last : relativeLast V (sharpMarkedDefBase V B) (V.succ k) (V.app F (V.succ k)) := by
    refine ⟨F,t,?_⟩
    obtain ⟨_,_,rfl,fm,_⟩ := t
    exact (fm.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2
  obtain ⟨O,o,_⟩ := sharp_actual_em_canonical_at oa last
  refine ⟨_,_,_,oa,o,fun x xu => ?_⟩
  obtain ⟨b,L,ob,lev,xl⟩ := sub x xu
  obtain ⟨Q,q,_⟩ := sharp_actual_em_canonical_at ob lev
  apply Classical.byContradiction
  intro no
  obtain ⟨j,⟨W,R,⟨oj,r⟩,xw⟩,bj⟩ := bound _ _ xu ⟨_,_,⟨oa,o⟩,no⟩ oa
    ((V.mem_succ _ _).mpr (.inr rfl)) b ob
  exact xw ((sharp_actual_em_canonical_prior ob oj ((V.mem_succ _ _).mpr (.inl bj)) q r).1 _ xl)

def sharpEMClassOrder (V : ZFCModel.{0}) (B U O : V.obj) : Prop :=
  ∃ a W, V.Ordinal a ∧ sharpEMCanonicalAt V B a W O ∧ V.sub U W

theorem sharp_actual_em_class_order (sub : ∀ x, V.mem x U → sharpLiteralConstructible V B x) :
    ∃ O, sharpEMClassOrder V B U O := by
  obtain ⟨_,_,_,oa,f,u⟩ := sharp_actual_em_bounded_class sub
  exact ⟨_,_,_,oa,f,u⟩

theorem sharp_actual_em_class_minima (c : sharpEMClassOrder V B U O) : sharpEMMinima V U O := by
  obtain ⟨a,W,oa,f,u⟩ := c
  obtain ⟨_,r,m⟩ := sharp_actual_em_canonical_at oa (sharp_actual_em_order_last f)
  obtain ⟨_,rfl⟩ := sharp_actual_em_canonical_unique oa f r
  exact ⟨fun x y xu yu => m.1 x y (u _ xu) (u _ yu),fun X h => m.2 X (fun _ hx => u _ (h _ hx))⟩

theorem sharp_actual_em_class_order_agree {T R : V.obj}
    (c : sharpEMClassOrder V B U O) (d : sharpEMClassOrder V B T R)
    (x y : V.obj) (xu : V.mem x U) (yu : V.mem y U) (xt : V.mem x T) (yt : V.mem y T) :
    V.atPair O x y ↔ V.atPair R x y := by
  obtain ⟨a,_,oa,f,u⟩ := c
  obtain ⟨b,_,ob,h,t⟩ := d
  rcases sharp_actual_em_receiver_compare oa ob with eq|lt|gt
  · subst b
    rw [(sharp_actual_em_canonical_unique oa f h).2]
  · exact (sharp_actual_em_canonical_prior oa ob ((V.mem_succ _ _).mpr (.inl lt)) f h).2.1
      x y (u _ xu) (u _ yu)
  · exact ((sharp_actual_em_canonical_prior ob oa ((V.mem_succ _ _).mpr (.inl gt)) h f).2.1
      x y (t _ xt) (t _ yt)).symm
end IU13B2.Dyadic.InternalTree.Loom
