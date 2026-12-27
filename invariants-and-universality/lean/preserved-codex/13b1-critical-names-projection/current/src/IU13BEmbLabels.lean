import IU13BEmbRelative
import IU11121Checks

/-! Transfer the full check-name certificate, including its reverse
clause for every label occurring in a child edge. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU11121.Extension
variable {M : ZFCModel.{0}} {X N j D T x u : M.obj}

namespace Emb

theorem key_mem (tx : M.isTrans X) (mt : M.mem T X) (p : M.atPair T x u) :
    M.mem x X := by
  have link := tx _ mt _ p
  have pair := tx _ link (M.pair x u) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tx _ pair _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))

def FormulaLabels (M : ZFCModel.{0}) (X D T : M.obj) :=
  ∀ x, M.mem x X → ∀ u, M.mem u X → Link M X T x u →
    (∀ y, M.mem y X → M.mem y x →
      ∃ v, M.mem v X ∧ Link M X T y v ∧
        ∀ p, M.mem p X → M.mem p D → Link M X u v p) ∧
    (∀ v, M.mem v X → ∀ p, M.mem p X → Link M X u v p →
      ∃ y, M.mem y X ∧ M.mem y x ∧ Link M X T y v)

theorem dConditionLink (M : ZFCModel.{0}) :
    Adm M (fun X v => Link M X (v 3) (v 5) (v 6)) := by
  have l := ((member M 10 8).iff ((equal M 10 5).or (equal M 10 5))).all 10
  have r := ((member M 10 9).iff ((equal M 10 5).or (equal M 10 6))).all 10
  have e := ((member M 10 7).iff ((equal M 10 8).or (equal M 10 9))).all 10
  exact ((((member M 7 3).and (l.and (r.and e))).some 9).some 8).some 7

theorem dFormulaLabels (M : ZFCModel.{0}) :
    Adm M (fun X v => FormulaLabels M X (v 0) (v 2)) := by
  have step := ((member M 6 0).imp (dConditionLink M)).all 6
  have forth := ((member M 4 1).imp (((dLink M).and step).some 5)).all 4
  have back := (((dConditionLink M).imp (((member M 4 1).and (dLink M)).some 4)).all 6).all 5
  exact (((dMainLink M).imp (forth.and back)).all 3).all 1

theorem labels_iff (tx : M.isTrans X) (md : M.mem D X) (mt : M.mem T X) :
    FormulaLabels M X D T ↔ Labels M D T := by
  constructor
  · intro f a b e
    have ma := key_mem tx mt e
    have mb := edge_mem tx mt e
    have recs := f _ ma _ mb ((link_iff tx mt ma mb).mpr e)
    constructor
    · intro y ya
      have my := tx _ ma _ ya
      obtain ⟨v,mv,k,g⟩ := recs.1 _ my ya
      refine ⟨v,(link_iff tx mt my mv).mp k,fun p pd => ?_⟩
      have mp := tx _ md _ pd
      exact (link_iff tx mb mv mp).mp (g p mp pd)
    · intro v p z
      have mv := key_mem tx mb z
      have mp := edge_mem tx mb z
      obtain ⟨y,my,ya,k⟩ := recs.2 _ mv _ mp ((link_iff tx mb mv mp).mpr z)
      exact ⟨_,ya,(link_iff tx mt my mv).mp k⟩
  · intro f a ma b mb e
    have recs := f a b ((link_iff tx mt ma mb).mp e)
    constructor
    · intro y my ya
      obtain ⟨v,k,g⟩ := recs.1 y ya
      have mv := edge_mem tx mt k
      exact ⟨_,mv,(link_iff tx mt my mv).mpr k,fun p mp pd =>
        (link_iff tx mb mv mp).mpr (g p pd)⟩
    · intro v mv p mp z
      obtain ⟨y,ya,k⟩ := recs.2 v p ((link_iff tx mb mv mp).mp z)
      have my := tx _ ma _ ya
      exact ⟨_,my,ya,(link_iff tx mt my mv).mpr k⟩

end Emb

theorem Elementary.labels (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (md : M.mem D X) (mt : M.mem T X) (l : Labels M D T) :
    Labels M (M.app j D) (M.app j T) :=
  (Emb.labels_iff tn (e.1.2 _ md).1 (e.1.2 _ mt).1).mp
    ((e.transfer3 (Emb.dFormulaLabels M) md md mt).mp ((Emb.labels_iff tx md mt).mpr l))

theorem Elementary.checked (e : Elementary M X N j) (tx : M.isTrans X)
    (tn : M.isTrans N) (md : M.mem D X) (mt : M.mem T X) (l : Labels M D T)
    (p : M.atPair T x u) : Checked M (M.app j D) (M.app j x) (M.app j u) :=
  ⟨_,e.labels tx tn md mt l,e.atPair tx tn mt p⟩

end IU13B1.Large
