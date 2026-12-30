import IU13BNativeRule5FactorParameters

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B1.RankClock.Rule5.Factor

private theorem derive_ordered_adm_above (V : ZFCModel.{0}) (b u x y : Nat)
    (hu : u < b) (hx : x < b) (hy : y < b) :
    Adm V (fun X v => DeriveOrdered V X (v u) (v x) (v y)) := by
  have l := ((Emb.member V (b+2) b).iff
    ((Emb.equal V (b+2) x).or (Emb.equal V (b+2) x))).all (b+2)
  have r := ((Emb.member V (b+2) (b+1)).iff
    ((Emb.equal V (b+2) x).or (Emb.equal V (b+2) y))).all (b+2)
  have h := ((Emb.member V (b+2) u).iff
    ((Emb.equal V (b+2) b).or (Emb.equal V (b+2) (b+1)))).all (b+2)
  refine (((l.and (r.and h)).some (b+1)).some b).congr ?_
  intro X v
  simp (disch := omega) only [DeriveOrdered,Critical.IsPair,Function.update_self,Function.update_of_ne]

/-- The exact bounded graph test, with fresh bound-variable slots
allocated above whatever parameter slots are actually used. -/
theorem derive_edge_adm_wide (V : ZFCModel.{0}) (b f i x : Nat)
    (hf : f < b) (hi : i < b) (hx : x < b) :
    Adm V (fun Z v => DeriveEdge V Z (v f) (v i) (v x)) := by
  have a := derive_ordered_adm_above V (b+1) b i x (by omega) (by omega) (by omega)
  refine (((Emb.member V b f).and a).some b).congr ?_
  intro Z v
  simp (disch := omega) only [DeriveEdge,Function.update_self,Function.update_of_ne]

end IU13B1.RankClock.Rule5.Factor
