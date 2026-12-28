import IU13BCertDifference

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


def Full (M : ZFCModel.{0}) (E T D : M.obj) :=
  ∀ q u v, Row M T q u v ↔ M.atPair E q q ∧ M.mem u D ∧ M.mem v D ∧ Apart M E q u v

theorem full (D : M.obj) : ∃ T, Full M L.edges T D := by
  obtain ⟨W,hW⟩ := M.cartesian D D
  have d : M.D (fun s => ∃ x y, s 1 = M.ordered x y ∧ Apart M (s 5) (s 0) x y) := by
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    exact (ZFCModel.D.orderedEq M 3 1 0).both (dApart M 7 2 1 0)
  obtain ⟨T,t⟩ := M.relate L.carrier W (M.env L.edges)
    (fun s => ∃ x y, s 1 = M.ordered x y ∧ Apart M (s 2) (s 0) x y) d
  refine ⟨T,?_⟩
  intro q u v
  rw [diag L,←L.valid]
  constructor
  · intro m
    obtain ⟨p,z,hp,hz,k⟩ := t.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    obtain ⟨x,y,dx,dy,e⟩ := (hW _).mp hz
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨x,y,e,a⟩ := (t.2 _ _ hp hz).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨hp,dx,dy,a⟩
  rintro ⟨v,dx,dy,m⟩
  exact (t.2 _ _ v ((hW _).mpr ⟨_,_,dx,dy,rfl⟩)).mpr ⟨_,_,rfl,m⟩

theorem difference (tr : M.isTrans D) (k : Full M L.edges T D)
    (da : M.mem a D) (db : M.mem b D)
    (h : ¬ Forward P (Bisim M L.edges) p a b) :
    Difference M L.edges T p a b := by
  unfold Forward at h
  simp only [not_forall] at h
  obtain ⟨r,x,l,z,n⟩ := h
  refine ⟨r,x,(L.edge _ _).mpr l,(reads_iff L).mpr z,?_⟩
  intro s y hs e
  have m := (L.edge _ _).mp hs
  have u := (reads_iff L).mp e
  refine (k _ _ _).mpr ⟨(diag L).mpr m.1,trans_child tr da z,trans_child tr db u,?_⟩
  intro t ht j
  have g := (L.edge _ _).mp ht
  exact n ⟨_,_,g.trans m,u.mono g,j⟩

theorem separates (tr : M.isTrans D) (k : Full M L.edges T D) :
    Separates M L.edges T := by
  intro p a b _ w q e
  obtain ⟨_,da,db,n⟩ := (k _ _ _).mp w
  by_cases l : Forward P (Bisim M L.edges) q a b
  · exact .inr (difference L tr k db da fun r => n _ e
      (close L ((L.edge _ _).mp e).1 l r))
  exact .inl (difference L tr k da db l)

def Omits (M : ZFCModel.{0}) (E p a b : M.obj) :=
  ∃ T, Separates M E T ∧ ∀ q v, M.atPair E q p → IU11121.Extension.Reads M E q v b → Row M T q a v

theorem omits_iff :
    Omits M L.edges p a b ↔ ∀ q, M.atPair L.edges q p → ¬Belongs M L.edges q a b := by
  constructor
  · rintro ⟨T,t,k⟩ q e ⟨v,m,h⟩
    exact excludes L t (k _ _ e m) q ((diag L).mpr ((L.edge _ _).mp e).1) h
  intro n
  obtain ⟨D,t,da,db⟩ := two_in (V := M) (a := a) (b := b)
  obtain ⟨T,k⟩ := full L D
  refine ⟨T,separates L t k,?_⟩
  intro q v e z
  have m := (L.edge _ _).mp e
  have u := (reads_iff L).mp z
  refine (k _ _ _).mpr ⟨(diag L).mpr m.1,da,trans_child t db u,?_⟩
  intro r l b
  have h := (L.edge _ _).mp l
  exact n _ ((L.edge _ _).mpr (h.trans m)) ⟨v,(reads_iff L).mpr (u.mono h),b⟩

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
