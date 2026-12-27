import IU13BEmbBisimLocal

/-! Coordinates 0 and 1 hold the two parameters, 2 to 4 the tested
row, 5 to 8 the two successive conditions and names. Higher coordinates
are bound locally by the edge and pair tests. -/
namespace IU13B1.Large.Emb.BisimTest
open IU16410 IU16410.ZFCModel
variable (M : ZFCModel.{0})

theorem edge_test (f a b : Nat) (hf : f < 10) (ha : a < 10) (hb : b < 10) :
    Adm M (fun X v => Link M X (v f) (v a) (v b)) := by
  have l := ((member M 13 11).iff ((equal M 13 a).or (equal M 13 a))).all 13
  have r := ((member M 13 12).iff ((equal M 13 a).or (equal M 13 b))).all 13
  have g := ((member M 13 10).iff ((equal M 13 11).or (equal M 13 12))).all 13
  refine (((((member M 10 f).and (l.and (r.and g))).some 12).some 11).some 10).congr ?_
  intro X v
  simp (disch := omega) only [Link,IsPair,Function.update_self,Function.update_of_ne]

theorem read_test (p a b : Nat) (hp : p < 9) (ha : a < 9) (hb : b < 9) :
    Adm M (fun X v => ReadIn M X (v 0) (v p) (v a) (v b)) := by
  have l := edge_test M 0 p 9 (by decide) (by omega) (by decide)
  have r := edge_test M b a 9 (by omega) (by omega) (by decide)
  refine ((l.and r).some 9).congr ?_
  intro X v
  simp (disch := omega) only [ReadIn,Function.update_self,Function.update_of_ne]

theorem row_test (p a b : Nat) (hp : p < 9) (ha : a < 9) (hb : b < 9) :
    Adm M (fun X v => RowIn M X (v 1) (v p) (v a) (v b)) := by
  have z := edge_test M 1 p 9 (by decide) (by omega) (by decide)
  have l := ((member M 12 10).iff ((equal M 12 a).or (equal M 12 a))).all 12
  have r := ((member M 12 11).iff ((equal M 12 a).or (equal M 12 b))).all 12
  have g := ((member M 12 9).iff ((equal M 12 10).or (equal M 12 11))).all 12
  refine ((z.and (((l.and (r.and g)).some 11).some 10)).some 9).congr ?_
  intro X v
  simp (disch := omega) only [RowIn,IsPair,Function.update_self,Function.update_of_ne]

theorem step_test (a b : Nat) (ha : a < 5) (hb : b < 5) :
    Adm M (fun X v => StepIn M X (v 0) (v 1) (v 2) (v a) (v b)) := by
  have qp := edge_test M 0 5 2 (by decide) (by decide) (by decide)
  have x := read_test M 5 6 a (by decide) (by decide) (by omega)
  have rq := edge_test M 0 7 5 (by decide) (by decide) (by decide)
  have y := read_test M 7 8 b (by decide) (by decide) (by omega)
  have r := row_test M 7 6 8 (by decide) (by decide) (by decide)
  have v := ((rq.and (y.and r)).some 8).some 7
  refine (((qp.imp (x.imp v)).all 6).all 5).congr ?_
  intro X s
  simp (disch := omega) only [StepIn,Function.update_self,Function.update_of_ne]

theorem certificate_test : Adm M (fun X v => CertIn M X (v 0) (v 1)) := by
  have valid := edge_test M 0 2 2 (by decide) (by decide) (by decide)
  have row := row_test M 2 3 4 (by decide) (by decide) (by decide)
  have f := step_test M 3 4 (by decide) (by decide)
  have g := step_test M 4 3 (by decide) (by decide)
  exact (((valid.imp (row.imp (f.and g))).all 4).all 3).all 2

end IU13B1.Large.Emb.BisimTest
