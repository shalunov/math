import IU13BWRanks

/-! The relation of pairs of interpretations of corresponding names is
an actual internal set. No single-valuedness or elementarity assumption
is made. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

def World (E : ZFCModel.{0}) (T X U : E.obj) :=
  ∀ y, E.mem y U ↔ ∃ u, E.mem u X ∧ Value E T u y

theorem World.trans {E : ZFCModel.{0}} {T X U : E.obj}
    (w : World E T X U) (t : E.isTrans X) : E.isTrans U := by
  intro y hy z hz
  obtain ⟨u,m,v⟩ := (w _).mp hy
  obtain ⟨b,k,r⟩ := v.children.2 _ hz
  exact (w z).mpr ⟨b,k.inside t m,r⟩

def Link (E : ZFCModel.{0}) (T X j x y : E.obj) :=
  ∃ u v, E.mem u X ∧ E.atPair j u v ∧ Value E T u x ∧ Value E T v y

theorem link_old {X : M.obj} (e : M.Map j X N) (x y : (extension A g).obj) :
    Link (extension A g) T (check A g X) (check A g j) x y ↔
      ∃ u, M.mem u X ∧ Value (extension A g) T (check A g u) x ∧
        Value (extension A g) T (check A g (M.app j u)) y := by
  constructor
  · rintro ⟨u,v,_,p,tx,ty⟩
    obtain ⟨a,m,r⟩ := (old_members A g _ _).mp p
    obtain ⟨i,hi,rfl⟩ := e.1 _ m
    rw [old_ordered] at r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := extension A g) r
    exact ⟨_,hi,tx,ty⟩
  · rintro ⟨u,m,k,l⟩
    exact ⟨check A g u,check A g (M.app j u),(old_iff A g _ _).mpr m,
      ((base A g).graph _ _ _).mpr (e.2 _ m).2,k,l⟩

def Paired (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (T : (extension A g).obj) (X N j : M.obj) (U Y J : (extension A g).obj) :=
  let E := extension A g
  E.isTrans U ∧ E.isTrans Y ∧ World E T (check A g X) U ∧ World E T (check A g N) Y ∧
    (∀ z, E.mem z J → ∃ x y, E.mem x U ∧ E.mem y Y ∧ z = E.ordered x y) ∧
    (∀ x, E.mem x U → ∃ y, E.atPair J x y) ∧
    ∀ x y, E.atPair J x y ↔ ∃ u, M.mem u X ∧ E.Val T (check A g u) x ∧
      E.Val T (check A g (M.app j u)) y

theorem pair_names {X : M.obj} (tx : M.isTrans X) (n : M.isTrans N) (e : M.Map j X N)
    (T : (extension A g).obj) : ∃ U Y J, Paired A g T X N j U Y J := by
  let E := extension A g
  let i := base A g
  have xt := trans_image i tx
  have nt := trans_image i n
  obtain ⟨U,w⟩ := range_of_values E (i.j X) T
  obtain ⟨Y,r⟩ := range_of_values E (i.j N) T
  obtain ⟨J,q⟩ := E.relate U Y (push T (push (i.j X) (E.env (i.j j))))
    (fun s => Link E (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold Link; apply D.some; apply D.some; exact (D.atom E 1 8).both ((D.atPair E 9 1 0).both ((dValue E 7 1 2).both (dValue E 7 0 3))))
  change E.Rel U Y J (Link E T (i.j X) (i.j j)) at q
  have eq (x y : E.obj) : E.atPair J x y ↔
      ∃ u, M.mem u X ∧ E.Val T (i.j u) x ∧ E.Val T (i.j (M.app j u)) y := by
    constructor
    · intro p
      obtain ⟨a,b,ha,hb,t⟩ := q.1 _ p
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) t
      obtain ⟨u,m,l,k⟩ := (link_old A g e x y).mp ((q.2 _ _ ha hb).mp p)
      exact ⟨_,m,(val_iff xt ((i.mem _ _).mpr m)).mpr l,
        (val_iff nt ((i.mem _ _).mpr (e.2 _ m).1)).mpr k⟩
    · rintro ⟨u,m,l,k⟩
      have a := (i.mem _ _).mpr m
      have b := (i.mem _ _).mpr (e.2 _ m).1
      have l' := (val_iff xt a).mp l
      have k' := (val_iff nt b).mp k
      exact (q.2 _ _ ((w _).mpr ⟨_,a,l'⟩) ((r _).mpr ⟨_,b,k'⟩)).mpr
        ((link_old A g e x y).mpr ⟨u,m,l',k'⟩)
  refine ⟨U,Y,J,World.trans w xt,World.trans r nt,w,r,q.1,?_,eq⟩
  intro x hx
  obtain ⟨u,mu,v⟩ := (w x).mp hx
  obtain ⟨a,ma,rfl⟩ := (i.members _ _).mp mu
  have b := (i.mem _ _).mpr (e.2 _ ma).1
  obtain ⟨y,h⟩ := total nt T b
  exact ⟨y,(eq _ _).mpr ⟨a,ma,(val_iff xt mu).mpr v,(val_iff nt b).mpr h⟩⟩

end IU13B1.SmallNames
