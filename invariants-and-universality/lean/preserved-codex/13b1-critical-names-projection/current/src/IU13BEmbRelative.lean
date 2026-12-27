import IU13BEmbCover
import IU13BWCoherence

/-! The level recursion is transferred with *all* subset candidates
in the target as tests. The target need not contain every subset. -/
namespace IU13B1.Large.Emb
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X N j δ V a A : M.obj}

theorem edge_mem (tx : M.isTrans X) (mv : M.mem V X) (p : M.atPair V a A) :
    M.mem A X := by
  have link := tx _ mv _ p
  have pair := tx _ link (M.pair a A) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tx _ pair _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))

def FormulaLevels (M : ZFCModel.{u}) (X δ V : M.obj) :=
  ∀ a, M.mem a X → M.mem a δ →
    (∃ A, M.mem A X ∧ Link M X V a A) ∧
    ∀ A, M.mem A X → Link M X V a A → ∀ z, M.mem z X →
      (M.mem z A ↔ ∃ b, M.mem b X ∧ M.mem b a ∧
        ∃ B, M.mem B X ∧ Link M X V b B ∧ ∀ t, M.mem t X → M.mem t z → M.mem t B)

theorem dMainLink (M : ZFCModel.{u}) :
    Adm M (fun X v => Link M X (v 2) (v 1) (v 3)) := by
  have l := ((member M 9 7).iff ((equal M 9 1).or (equal M 9 1))).all 9
  have r := ((member M 9 8).iff ((equal M 9 1).or (equal M 9 3))).all 9
  have e := ((member M 9 6).iff ((equal M 9 7).or (equal M 9 8))).all 9
  exact ((((member M 6 2).and (l.and (r.and e))).some 8).some 7).some 6

theorem dFormulaLevels (M : ZFCModel.{u}) :
    Adm M (fun X v => FormulaLevels M X (v 0) (v 2)) := by
  have incl := ((member M 7 6).imp (member M 7 5)).all 7
  have prior := ((member M 4 1).and (((dLink M).and incl).some 5)).some 4
  have record := ((dMainLink M).imp (((member M 6 3).iff prior).all 6)).all 3
  exact ((member M 1 0).imp (((dMainLink M).some 3).and record)).all 1

def RelativeLevels (M : ZFCModel.{u}) (X δ V : M.obj) :=
  ∀ a, M.mem a δ →
    (∃ A, M.atPair V a A) ∧
    ∀ A, M.atPair V a A → ∀ z, M.mem z X →
      (M.mem z A ↔ ∃ b, M.mem b a ∧ ∃ B, M.atPair V b B ∧ M.sub z B)

theorem formula_iff (tx : M.isTrans X) (md : M.mem δ X) (mv : M.mem V X) :
    FormulaLevels M X δ V ↔ RelativeLevels M X δ V := by
  constructor
  · intro h a ha
    have ma := tx _ md _ ha
    obtain ⟨⟨A,mA,p⟩,t⟩ := h a ma ha
    refine ⟨⟨_,(link_iff tx mv ma mA).mp p⟩,fun W w z mz => ?_⟩
    have mw := edge_mem tx mv w
    rw [t _ mw ((link_iff tx mv ma mw).mpr w) z mz]
    constructor
    · rintro ⟨b,mb,ba,B,mB,r,s⟩
      exact ⟨_,ba,_,(link_iff tx mv mb mB).mp r,fun y l => s y (tx _ mz _ l) l⟩
    · rintro ⟨b,ba,B,r,s⟩
      have mb := tx _ ma _ ba
      have mB := edge_mem tx mv r
      exact ⟨b,mb,ba,B,mB,(link_iff tx mv mb mB).mpr r,fun y _ => s y⟩
  · intro h a ma ha
    obtain ⟨⟨A,p⟩,t⟩ := h a ha
    have mA := edge_mem tx mv p
    refine ⟨⟨_,mA,(link_iff tx mv ma mA).mpr p⟩,fun W mw w z mz => ?_⟩
    rw [t _ ((link_iff tx mv ma mw).mp w) z mz]
    constructor
    · rintro ⟨b,ba,B,r,s⟩
      have mb := tx _ ma _ ba
      have mB := edge_mem tx mv r
      exact ⟨b,mb,ba,B,mB,(link_iff tx mv mb mB).mpr r,fun y _ => s y⟩
    · rintro ⟨b,mb,ba,B,mB,r,s⟩
      exact ⟨_,ba,_,(link_iff tx mv mb mB).mp r,fun y l => s y (tx _ mz _ l) l⟩

theorem relative (X : M.obj) (v : levels M δ V) (o : M.Ordinal δ) :
    RelativeLevels M X δ V := by
  obtain ⟨_,m⟩ := v.1
  intro a ha
  refine ⟨⟨_,(m.2 _ (below_top ha)).2⟩,fun A p z _ => ?_⟩
  rw [← map_at m p,v.2 _ (below_top ha)]
  apply exists_congr
  intro b
  apply and_congr_right
  intro ba
  exact ⟨fun s => ⟨_,(m.2 _ (below_top (o.1 _ ha _ ba))).2,s⟩,by
    rintro ⟨B,r,s⟩
    rwa [map_at m r]⟩

theorem transfer_levels (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (md : M.mem δ X) (mv : M.mem V X)
    (v : levels M δ V) (o : M.Ordinal δ) :
    RelativeLevels M N (M.app j δ) (M.app j V) :=
  (formula_iff tn (e.1.2 _ md).1 (e.1.2 _ mv).1).mp
    ((e.transfer3 (dFormulaLevels M) md md mv).mp
      ((formula_iff tx md mv).mpr (relative X v o)))

end IU13B1.Large.Emb
