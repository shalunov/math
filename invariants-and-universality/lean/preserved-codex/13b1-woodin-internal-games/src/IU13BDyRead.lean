import IU13BDyPath

/-! The rule can read a prescribed tape or generate the greedy expansion of a point. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}

theorem centers (s : Setup L J F) (h : Center M F a b c) (k : Center M F a b d) : c = d := by
  obtain ⟨_,rfl,e⟩ := h
  obtain ⟨_,rfl,f'⟩ := k
  exact (map_at s.tab.1 e).symm.trans (map_at s.tab.1 f')

theorem run (s : Setup L J F) (R : M.obj) :
    ∃ x u, real M x ∧ Path L J F x u ∧
      ∀ i a b c, PairAt M u i a b → Center M F a b c → (M.mem i x ↔ M.atPair R i c) := by
  obtain ⟨u,m,e,h⟩ := auto s R
  obtain ⟨x,k⟩ := M.cut M.omega (push u (push F (M.env R)))
    (fun t => ∃ a b c, PairAt M (t 1) (t 0) a b ∧ Center M (t 2) a b c ∧ M.atPair (t 3) (t 0) c)
    (by unfold Center
        repeat first | apply def_pairAt | apply D.orderedEq | apply D.atPair | apply D.both | apply D.some)
  change ∀ i, M.mem i x ↔ M.mem i M.omega ∧
    ∃ a b c, PairAt M u i a b ∧ Center M F a b c ∧ M.atPair R i c at k
  have read (i a b c) (p : PairAt M u i a b) (q : Center M F a b c) :
      M.mem i x ↔ M.atPair R i c := by
    constructor
    · intro y
      obtain ⟨_,_,_,_,⟨z,w,t'⟩,l,v⟩ := (k _).mp y
      obtain ⟨z',w',t''⟩ := p
      obtain rfl := (map_at m w).symm.trans (map_at m w')
      obtain ⟨rfl,rfl⟩ := (rows_unique t' t'').2
      rwa [centers s q l]
    · intro y
      obtain ⟨z,w,row⟩ := p
      exact (k _).mpr ⟨(pair_domain m w).1,_,_,_,⟨_,w,by assumption⟩,q,y⟩
  refine ⟨x,u,(M.laws.power_spec _ _).mpr (fun _ n => ((k _).mp n).1),⟨m,e,?_⟩,read⟩
  intro i a b p
  obtain ⟨c,w,y⟩ := h _ _ _ p
  refine ⟨c,_,w,rfl,?_⟩
  rwa [read i a b c p w]

theorem prescribed (s : Setup L J F) (_hx : real M x) : ∃ u, Path L J F x u := by
  obtain ⟨R,r'⟩ := M.cartesian x L.X
  obtain ⟨y,u,_,w,h⟩ := Dyad.run s R
  refine ⟨u,w.1,w.2.1,?_⟩
  intro i a b p
  obtain ⟨c,m,k,j'⟩ := step s w p
  have iff' : M.mem i y ↔ M.mem i x := by
    rw [h i a b c p k]
    constructor
    · intro t'
      obtain ⟨_,_,n,_,e⟩ := (r' _).mp t'
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact n
    · exact fun a' => (r' _).mpr ⟨_,_,a',(less s.valid m.1).2,rfl⟩
  refine ⟨c,_,k,rfl,?_⟩
  rwa [←iff']

def Inside (M : ZFCModel.{u}) (order u y : M.obj) :=
  ∀ i a b, PairAt M u i a b → (a = y ∨ M.atPair order a y) ∧ (y = b ∨ M.atPair order y b)

def Greedy (L : Line M) (F x u y : M.obj) :=
  ∀ i a b c, PairAt M u i a b → Center M F a b c → (M.mem i x ↔ ¬ L.lt y c)

theorem greedy (s : Setup L J F) (seg : Segment M L.X L.order L.z L.o I) (hy : M.mem y I) :
    ∃ x u, real M x ∧ Path L J F x u ∧ Greedy L F x u y ∧ Inside M L.order u y := by
  obtain ⟨R,r'⟩ := M.relate M.omega L.X (push L.order (M.env y))
    (fun t => ¬ M.atPair (t 2) (t 3) (t 1)) (by int16410)
  obtain ⟨x,u,hx,w,h⟩ := Dyad.run s R
  have g : Greedy L F x u y := by
    rintro i a b c p ⟨_,rfl,k⟩
    exact (h i a b c p ⟨_,rfl,k⟩).trans
      (r'.2 _ _ (info s w p).1 (pair_domain s.tab.1 k).2)
  refine ⟨x,u,hx,w,g,?_⟩
  obtain ⟨m,z,o⟩ := (seg _).mp hy
  have inv : ∀ i, M.mem i M.omega → ∀ a b, PairAt M u i a b → L.le a y ∧ L.le y b := by
    refine M.induct (push u (push y (M.env L.order)))
      (fun t => ∀ a b, PairAt M (t 1) (t 0) a b →
        (a = t 2 ∨ M.atPair (t 3) a (t 2)) ∧ (t 2 = b ∨ M.atPair (t 3) (t 2) b))
      (by repeat first | apply def_pairAt | apply D.equal | apply D.atPair | apply D.both |
            apply D.either | apply D.every | apply D.imp) ?_ ?_
    · intro a b p
      obtain ⟨rfl,rfl⟩ := unique w p w.2.1
      exact ⟨z,o⟩
    · intro i hi ih a b p
      obtain ⟨d,e,l⟩ := exists_row w i hi
      obtain ⟨a',b'⟩ := ih _ _ l
      obtain ⟨c,v,k,t'⟩ := step s w l
      rcases t' with ⟨n,d'⟩|⟨n,d'⟩
      · obtain ⟨rfl,rfl⟩ := unique w p d'
        exact ⟨to_left s.valid (less s.valid v.1).2 m ((g _ _ _ _ l k).mp n),b'⟩
      · obtain ⟨rfl,rfl⟩ := unique w p d'
        exact ⟨a',.inr (Classical.byContradiction fun ne => n ((g _ _ _ _ l k).mpr ne))⟩
  exact fun i a b p => inv _ (info s w p).1 a b p

end IU13B.ModelBT.Line.Dyad
