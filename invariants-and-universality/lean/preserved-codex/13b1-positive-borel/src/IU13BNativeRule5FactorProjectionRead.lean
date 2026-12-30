import IU13BNativeRule5FactorClosedAtoms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B1.RankClock.Rule5.Factor

variable {V : ZFCModel.{0}}

def ReplaceRead (V : ZFCModel.{0}) (n D i s a : V.obj) :=
  ∃ t, V.mem t D ∧ V.atPair t i a ∧
    ∀ k x y, V.mem k n → k ≠ i → V.atPair s k x → V.atPair t k y → x = y

theorem actual_replace_relation (V : ZFCModel.{0}) (C A n D i : V.obj) :
    ∃ R, V.Rel C A R (ReplaceRead V n D i) := by
  obtain ⟨R,h⟩ := V.relate C A (push n (push D (V.env i)))
    (fun s => ReplaceRead V (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold ReplaceRead; sets16410)
  exact ⟨R,h⟩

private def replaceIn (V : ZFCModel.{0}) (X n D i s a : V.obj) :=
  ∃ t, V.mem t X ∧ V.mem t D ∧ DeriveEdge V X t i a ∧
    ∀ k, V.mem k X → ∀ x, V.mem x X → ∀ y, V.mem y X →
      V.mem k n → k ≠ i → DeriveEdge V X s k x → DeriveEdge V X t k y → x = y

private def replaceRelIn (V : ZFCModel.{0}) (X C A R n D i : V.obj) :=
  ∀ s, V.mem s X → ∀ a, V.mem a X → V.mem s C → V.mem a A →
    (DeriveEdge V X R s a ↔ replaceIn V X n D i s a)

private theorem replaceRelIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => replaceRelIn V X (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) := by
  have s := derive_edge_adm_wide V 12 6 9 10 (by decide) (by decide) (by decide)
  have t := derive_edge_adm_wide V 12 8 9 11 (by decide) (by decide) (by decide)
  have m := Emb.member V 9 3
  have ne := (Emb.equal V 9 5).neg
  have eq := Emb.equal V 10 11
  have agree := (m.imp (ne.imp (s.imp (t.imp eq))) |>.all 11 |>.all 10 |>.all 9)
  have q := derive_edge_adm_wide V 12 8 5 7 (by decide) (by decide) (by decide)
  have r := derive_edge_adm_wide V 12 2 6 7 (by decide) (by decide) (by decide)
  have b := (((Emb.member V 8 4).and (q.and agree)).some 8)
  refine (((Emb.member V 6 0).imp ((Emb.member V 7 1).imp (r.iff b))) |>.all 7 |>.all 6).congr ?_
  intro X v
  simp (disch := decide) only [replaceRelIn,replaceIn,Function.update_self,Function.update_of_ne]

private theorem replaceIn_iff {X n D i s a : V.obj}
    (tx : V.isTrans X) (nX : V.mem n X) (DX : V.mem D X)
    (iX : V.mem i X) (sX : V.mem s X) (aX : V.mem a X) :
    replaceIn V X n D i s a ↔ ReplaceRead V n D i s a := by
  constructor
  · rintro ⟨t,tX,tD,tia,rep⟩
    refine ⟨t,tD,(derive_edge_iff tx tX iX aX).mp tia,?_⟩
    intro k x y kn ki sx ty
    have kX := tx _ nX _ kn
    have xX : V.mem x X := by
      have w := tx _ sX _ sx
      have p := tx _ w _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
      exact tx _ p _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    have yX : V.mem y X := by
      have w := tx _ tX _ ty
      have p := tx _ w _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
      exact tx _ p _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact rep _ kX _ xX _ yX kn ki ((derive_edge_iff tx sX kX xX).mpr sx) ((derive_edge_iff tx tX kX yX).mpr ty)
  · rintro ⟨t,tD,tia,rep⟩
    have tX := tx _ DX _ tD
    exact ⟨t,tX,tD,(derive_edge_iff tx tX iX aX).mpr tia,fun k kX x xX y yX kn ki sx ty =>
      rep k x y kn ki ((derive_edge_iff tx sX kX xX).mp sx) ((derive_edge_iff tx tX kX yX).mp ty)⟩

/-- A literal original graph of changing one coordinate transfers to
the actual target graph of that same internal-coordinate variation. -/
theorem elementary_replace_relation
    {X Y j C A R n D i : V.obj} (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y)
    (cX : V.mem C X) (aX : V.mem A X) (rX : V.mem R X)
    (nX : V.mem n X) (dX : V.mem D X) (iX : V.mem i X)
    (nf : V.app j n = n) (iffix : V.app j i = i)
    (src : V.Rel C A R (ReplaceRead V n D i)) :
    ∀ s a, V.mem s (V.app j C) → V.mem a (V.app j A) →
      (V.atPair (V.app j R) s a ↔ ReplaceRead V n (V.app j D) i s a) := by
  have original : replaceRelIn V X C A R n D i := by
    intro s sX a aX' cs aa
    exact (derive_edge_iff tx rX sX aX').trans ((src.2 _ _ cs aa).trans
      (replaceIn_iff tx nX dX iX sX aX').symm)
  let params := push C (push A (push R (push n (push D (V.env i)))))
  have pX : ∀ b, b < 6 → V.mem (params b) X := by
    intro b bb
    have cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cX
    · exact aX
    · exact rX
    · exact nX
    · exact dX
    · exact iX
  have tr := elementary_transfer_parameters e (replaceRelIn_adm V) 6 params iX pX
  have img : replaceRelIn V Y (V.app j C) (V.app j A) (V.app j R) n (V.app j D) i := by
    rw [← nf,← iffix]
    exact tr.mp original
  intro s a sc aa
  have sy := ty _ (e.1.2 _ cX).1 _ sc
  have ay := ty _ (e.1.2 _ aX).1 _ aa
  exact (derive_edge_iff ty (e.1.2 _ rX).1 sy ay).symm.trans ((img _ sy _ ay sc aa).trans
    (replaceIn_iff ty (nf ▸ (e.1.2 _ nX).1) (e.1.2 _ dX).1
      (iffix ▸ (e.1.2 _ iX).1) sy ay))

end IU13B1.RankClock.Rule5.Factor
