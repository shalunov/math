import IU13BMountDecoding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

theorem adm_map_high (M : ZFCModel.{0}) (d a f : Nat)
    (h : 2 < d) (k : 2 < a) (l : 2 < f) :
    Adm M (fun X v => MapInRank M X (v d) (v a) (v f)) := by
  have o := ordered_test M 0 1 2 (by decide) (by decide) (by decide)
  have edge := graphIn_adm_wide M (f+3) f 0 1 (by omega) (by omega) (by omega)
  have edge' := graphIn_adm_wide M (f+3) f 0 2 (by omega) (by omega) (by omega)
  have rows := ((member M 0 f).imp (((member M 1 d).and
    (((member M 2 a).and o).some 2)).some 1)).all 0
  have total := ((member M 0 d).imp (((member M 1 a).and edge).some 1)).all 0
  have func := (((edge.imp (edge'.imp (equal M 1 2))).all 2).all 1).all 0
  refine (rows.and (total.and func)).congr ?_
  intro X v
  simp (disch := omega) only [MapInRank,mapTotalIn,functionalIn,Function.update_self,Function.update_of_ne]

def PrefixAt (M : ZFCModel.{0}) (X D f n A : M.obj) :=
  ∃ t, M.mem t X ∧ MapInRank M X n D t ∧
    (∀ z, M.mem z X → M.mem z t → M.mem z f) ∧ M.mem t A

theorem prefix_iff (tx : M.isTrans X) (dx : M.mem D X) (nx : M.mem n X)
    (ax : M.mem A X) : PrefixAt M X D F n A ↔ PrefixIn M D F n A := by
  constructor
  · rintro ⟨t,b,u,r,m⟩
    exact ⟨t,(mapInRank_iff tx nx dx b).mp u,fun _ k => r _ (tx _ b _ k) k,m⟩
  rintro ⟨t,u,r,m⟩
  have b := tx _ ax _ m
  exact ⟨t,b,(mapInRank_iff tx nx dx b).mpr u,fun i _ => r i,m⟩

theorem prefix_adm (M : ZFCModel.{0}) (d f n a : Nat)
    (h : 2 < d) (k : 2 < f) (l : 2 < n) (t : 2 < a)
    (u : d < 20) (v : f < 20) (w : n < 20) (r : a < 20) :
    Adm M (fun X z => PrefixAt M X (z d) (z f) (z n) (z a)) := by
  have m := adm_map_high M n d 20 l h (by decide)
  have b := ((member M 0 20).imp (member M 0 f)).all 0
  refine ((m.and (b.and (member M 20 a))).some 20).congr ?_
  intro X z
  simp (disch := omega) only [PrefixAt,Function.update_self,Function.update_of_ne]
end IU13B1.Neeman
