import CrossLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

open IU11121.Forcing.Syntax
variable {S : IU11121.Forcing.Order M.toSets} (B : Presentation S) {N E v r : M.obj}

theorem localized (a N E : M.obj) : ∃ T D, LocalTables B a N E T D := by
  let X := children M N
  obtain ⟨W,w⟩ := coord_domain M a X
  obtain ⟨Y,y⟩ := M.cartesian X X
  obtain ⟨Z,z⟩ := coord_domain M a Y
  obtain ⟨T,l⟩ := M.relate B.carrier W (push a (push B.edges (M.env N)))
    (fun s => ∃ v, s 1 = M.ordered (s 2) v ∧ Belongs M (s 3) (s 0) v (s 4))
    (by repeat first | apply dBelongs | apply ZFCModel.D.orderedEq | apply ZFCModel.D.some |
        apply ZFCModel.D.both)
  obtain ⟨D',k⟩ := M.relate B.carrier Z (push a (push B.edges (M.env E)))
    (fun s => ∃ i v u, s 1 = M.ordered (s 2) i ∧ i = M.ordered v u ∧
      Interpret M (s 3) (edgeExpr M (s 4) v u) entryF (s 0))
    (by repeat first | apply definable_entry | apply ZFCModel.D.orderedEq |
        apply ZFCModel.D.some | apply ZFCModel.D.both)
  have dom (p t) (h : M.atPair T p t) : S.valid p ∧ M.mem t W := by
    obtain ⟨i,j,m,n,eq⟩ := l.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨(B.valid _).mp m,n⟩
  have ran (p t) (h : M.atPair D' p t) : S.valid p ∧ M.mem t Z := by
    obtain ⟨i,j,m,n,eq⟩ := k.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨(B.valid _).mp m,n⟩
  refine ⟨T,D',?_,?_,?_,?_⟩
  · intro p v hp
    have b := (B.valid _).mpr hp
    have t := interpret_iff B (.mem 0 1) (push v (M.env N)) hp
    constructor
    · intro d
      have u := (dom _ _ d).2
      obtain ⟨i,hi,eq⟩ := (w _).mp u
      obtain ⟨j,jv,f⟩ := (l.2 _ _ b u).mp d
      have r := (ordered_inj (M := M) eq).2
      have s := (ordered_inj (M := M) jv).2
      subst i j
      exact ⟨hi,t.mp f⟩
    · rintro ⟨hv,f⟩
      exact (l.2 _ _ b ((w _).mpr ⟨_,hv,rfl⟩)).mpr ⟨_,rfl,t.mpr f⟩
  · intro p v u hp
    have b := (B.valid _).mpr hp
    have t := interpret_iff B entryF (edgeExpr M E v u) hp
    constructor
    · intro d
      have m := (ran _ _ d).2
      obtain ⟨i,hi,eq⟩ := (z _).mp m
      have e := (ordered_inj (M := M) eq).2
      subst i
      obtain ⟨r,x,y',l₁,l₂,f⟩ := (k.2 _ _ b m).mp d
      have g := (ordered_inj (M := M) l₁).2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (g.trans l₂)
      exact ⟨((product_entry y _ _).mp hi).1,((product_entry y _ _).mp hi).2,t.mp f⟩
    · rintro ⟨hv,hu,f⟩
      exact (k.2 _ _ b ((z _).mpr ⟨_,(product_entry y _ _).mpr ⟨hv,hu⟩,rfl⟩)).mpr
        ⟨_,_,_,rfl,rfl,t.mpr f⟩
  · intro p v h
    obtain ⟨i,_,eq⟩ := (w _).mp (dom _ _ h).2
    exact ⟨(dom _ _ h).1,i,eq⟩
  · intro p v h
    obtain ⟨i,hi,eq⟩ := (z _).mp (ran _ _ h).2
    obtain ⟨x,u,_,_,rfl⟩ := (y _).mp hi
    exact ⟨(ran _ _ h).1,x,u,eq⟩

end IU13B2.Dyadic.Cross
