import SharpLiteralDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

/-- A partial graph must account for every predecessor in the hull.
The equations themselves will imply functionality by Foundation. -/
private def emLocalCollapse (V : ZFCModel.{0}) (H G : V.obj) : Prop :=
  ∀ x a, V.atPair G x a → V.mem x H ∧
    (∀ y, V.mem y H → V.mem y x → ∃ b, V.atPair G y b) ∧
    ∀ b, V.mem b a ↔ ∃ y, V.mem y H ∧ V.mem y x ∧ V.atPair G y b

private def emCollapseValue (V : ZFCModel.{0}) (H x a : V.obj) : Prop :=
  ∃ G, emLocalCollapse V H G ∧ V.atPair G x a

private theorem em_collapse_value_def (V : ZFCModel.{0}) (h x a : Nat) :
    V.D (fun s => emCollapseValue V (s h) (s x) (s a)) := by
  unfold emCollapseValue emLocalCollapse
  int16410

/-- Compare two actual graph fragments at a minimal disagreement. -/
private theorem em_collapse_value_unique {H x a b : V.obj}
    (ha : emCollapseValue V H x a) (hb : emCollapseValue V H x b) : a = b := by
  obtain ⟨G,goodG,gx⟩ := ha
  obtain ⟨J,goodJ,jx⟩ := hb
  obtain ⟨D,d⟩ := V.cut H (push G (V.env J))
    (fun s => ∃ u v, V.atPair (s 1) (s 0) u ∧ V.atPair (s 2) (s 0) v ∧ u ≠ v)
    (by int16410)
  change ∀ z, V.mem z D ↔ V.mem z H ∧
    ∃ u v, V.atPair G z u ∧ V.atPair J z v ∧ u ≠ v at d
  apply Classical.byContradiction
  intro ne
  have xd := (d x).mpr ⟨(goodG _ _ gx).1,a,b,gx,jx,ne⟩
  obtain ⟨z,zd,least⟩ := V.laws.foundation D (nonempty_set xd)
  obtain ⟨_,u,v,gu,jv,uv⟩ := (d z).mp zd
  obtain ⟨_,gd,gr⟩ := goodG _ _ gu
  obtain ⟨_,jd,jr⟩ := goodJ _ _ jv
  have same (y i j : V.obj) (yh : V.mem y H) (yz : V.mem y z)
      (gi : V.atPair G y i) (jj : V.atPair J y j) : i = j := by
    apply Classical.byContradiction
    intro ij
    exact least _ yz ((d y).mpr ⟨yh,i,j,gi,jj,ij⟩)
  apply uv
  apply V.laws.ext
  intro w
  rw [gr,jr]
  constructor
  · rintro ⟨y,yh,yz,gy⟩
    obtain ⟨j,jy⟩ := jd _ yh yz
    exact ⟨y,yh,yz,(same _ _ _ yh yz gy jy).symm ▸ jy⟩
  · rintro ⟨y,yh,yz,jy⟩
    obtain ⟨i,gy⟩ := gd _ yh yz
    exact ⟨y,yh,yz,(same _ _ _ yh yz gy jy) ▸ gy⟩

/-- Collect all locally defined values by internal Replacement. -/
private theorem em_collapse_graph (V : ZFCModel.{0}) (H : V.obj) :
    ∃ K T G, V.sub K H ∧ V.Map G K T ∧ V.Onto G K T ∧
      (∀ x, V.mem x K ↔ ∃ a, emCollapseValue V H x a) ∧
      emLocalCollapse V H G := by
  obtain ⟨K,k⟩ := V.cut H (V.env H)
    (fun s => ∃ a, emCollapseValue V (s 1) (s 0) a)
    (by apply D.some; exact em_collapse_value_def V 2 1 0)
  change ∀ x, V.mem x K ↔ V.mem x H ∧ ∃ a, emCollapseValue V H x a at k
  have kr (x : V.obj) : V.mem x K ↔ ∃ a, emCollapseValue V H x a := by
    refine (k x).trans ⟨And.right,?_⟩
    rintro ⟨a,G,p,e⟩
    exact ⟨(p _ _ e).1,a,G,p,e⟩
  obtain ⟨φ,r⟩ := em_collapse_value_def V 2 1 0
  have fr (x a : V.obj) : φ.holds V.mem (push a (push x (V.env H))) ↔
      emCollapseValue V H x a := r _
  obtain ⟨T,t⟩ := V.laws.replacement φ (V.env H) K (by
    intro x xk
    obtain ⟨a,v⟩ := (kr _).mp xk
    exact ⟨a,(fr _ _).mpr v,fun b fb => em_collapse_value_unique ((fr _ _).mp fb) v⟩)
  have tr (a : V.obj) : V.mem a T ↔ ∃ x, V.mem x K ∧ emCollapseValue V H x a :=
    (t a).trans (exists_congr fun x => and_congr_right fun _ => fr x a)
  obtain ⟨G,g⟩ := V.relate K T (V.env H)
    (fun s => emCollapseValue V (s 2) (s 0) (s 1))
    (em_collapse_value_def V 5 0 1)
  change V.Rel K T G (emCollapseValue V H) at g
  obtain ⟨gm,_⟩ := g.map (by
    intro x xk
    obtain ⟨a,v⟩ := (kr x).mp xk
    exact ⟨a,(tr a).mpr ⟨x,xk,v⟩,v,fun _ _ w => em_collapse_value_unique w v⟩)
  have gr (x a : V.obj) : V.atPair G x a ↔ emCollapseValue V H x a := by
    constructor
    · intro e
      obtain ⟨xk,at'⟩ := pair_domain gm e
      exact (g.2 _ _ xk at').mp e
    · intro v
      have xk := (kr x).mpr ⟨a,v⟩
      exact (g.2 _ _ xk ((tr a).mpr ⟨x,xk,v⟩)).mpr v
  refine ⟨K,T,G,fun x xk => ((k x).mp xk).1,gm,?_,kr,?_⟩
  · intro a at'
    obtain ⟨x,xk,v⟩ := (tr a).mp at'
    exact ⟨x,xk,map_at gm ((gr _ _).mpr v)⟩
  · intro x a e
    obtain ⟨J,p,j⟩ := (gr _ _).mp e
    obtain ⟨xh,down,eq⟩ := p _ _ j
    refine ⟨xh,?_,fun b => (eq b).trans ⟨?_,?_⟩⟩
    · intro y yh yx
      obtain ⟨b,jb⟩ := down _ yh yx
      exact ⟨b,(gr _ _).mpr ⟨J,p,jb⟩⟩
    · rintro ⟨y,yh,yx,jb⟩
      exact ⟨y,yh,yx,(gr _ _).mpr ⟨J,p,jb⟩⟩
    · rintro ⟨y,yh,yx,gb⟩
      obtain ⟨c,jc⟩ := down _ yh yx
      have cb : c = b := em_collapse_value_unique ⟨J,p,jc⟩ ((gr _ _).mp gb)
      exact ⟨y,yh,yx,cb ▸ jc⟩

private theorem em_collapse_extend {H G x a : V.obj}
    (p : emLocalCollapse V H G) (xh : V.mem x H) (absent : ∀ b, ¬ V.atPair G x b)
    (down : ∀ y, V.mem y H → V.mem y x → ∃ b, V.atPair G y b)
    (read : ∀ b, V.mem b a ↔ ∃ y, V.mem y H ∧ V.mem y x ∧ V.atPair G y b) :
    emCollapseValue V H x a := by
  let e := V.ordered x a
  let J := V.sUnion (V.pair G (V.singleton e))
  have more (y b : V.obj) : V.atPair J y b ↔ V.atPair G y b ∨ (y = x ∧ b = a) := by
    change V.mem (V.ordered y b) (V.sUnion (V.pair G (V.pair e e))) ↔ _
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨w,wj,ew⟩
      rcases (V.laws.pair_spec _ _ _).mp wj with rfl|rfl
      · exact .inl ew
      · have h : V.ordered y b = V.ordered x a :=
          ((V.laws.pair_spec _ _ _).mp ew).elim id id
        exact .inr (ordered_inj (M := V) h)
    · rintro (old|⟨rfl,rfl⟩)
      · exact ⟨G,(V.laws.pair_spec _ _ _).mpr (.inl rfl),old⟩
      · exact ⟨V.pair e e,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  refine ⟨J,?_,(more x a).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro y b jb
  have old : V.mem y H ∧ (∀ z, V.mem z H → V.mem z y → ∃ c, V.atPair G z c) ∧
      ∀ c, V.mem c b ↔ ∃ z, V.mem z H ∧ V.mem z y ∧ V.atPair G z c := by
    rcases (more _ _).mp jb with gb|⟨rfl,rfl⟩
    · exact p _ _ gb
    · exact ⟨xh,down,read⟩
  obtain ⟨yh,pred,eq⟩ := old
  refine ⟨yh,?_,fun c => (eq c).trans ⟨?_,?_⟩⟩
  · intro z zh zy
    obtain ⟨c,gz⟩ := pred _ zh zy
    exact ⟨c,(more _ _).mpr (.inl gz)⟩
  · rintro ⟨z,zh,zy,gz⟩
    exact ⟨z,zh,zy,(more _ _).mpr (.inl gz)⟩
  · rintro ⟨z,zh,zy,jz⟩
    rcases (more _ _).mp jz with gz|⟨rfl,_⟩
    · exact ⟨z,zh,zy,gz⟩
    · obtain ⟨u,gu⟩ := pred _ zh zy
      exact (absent u gu).elim

/-- The recursion on actual membership is total without a transitivity
assumption on the hull. Only internal subsets are used in Foundation. -/
theorem sharp_actual_em_membership_collapse (V : ZFCModel.{0}) (H : V.obj) :
    ∃ T F, V.Map F H T ∧ V.Onto F H T ∧ V.isTrans T ∧
      ∀ x, V.mem x H → ∀ b, V.mem b (V.app F x) ↔
        ∃ y, V.mem y H ∧ V.mem y x ∧ V.atPair F y b := by
  obtain ⟨K,T,G,kh,gm,go,kr,p⟩ := em_collapse_graph V H
  have hk (x : V.obj) (xh : V.mem x H) : V.mem x K := by
    apply Classical.byContradiction
    intro xk
    obtain ⟨N,n⟩ := V.cut H (V.env K) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
    change ∀ z, V.mem z N ↔ V.mem z H ∧ ¬ V.mem z K at n
    obtain ⟨z,zn,least⟩ := V.laws.foundation N (nonempty_set ((n _).mpr ⟨xh,xk⟩))
    obtain ⟨zh,zk⟩ := (n _).mp zn
    have down (y : V.obj) (yh : V.mem y H) (yz : V.mem y z) : ∃ b, V.atPair G y b := by
      have yk : V.mem y K := by
        apply Classical.byContradiction
        intro no
        exact least _ yz ((n _).mpr ⟨yh,no⟩)
      exact ⟨_,(gm.2 y yk).2⟩
    obtain ⟨a,ar⟩ := V.cut T (push H (push z (V.env G)))
      (fun s => ∃ y, V.mem y (s 1) ∧ V.mem y (s 2) ∧ V.atPair (s 3) y (s 0))
      (by int16410)
    change ∀ b, V.mem b a ↔ V.mem b T ∧
      ∃ y, V.mem y H ∧ V.mem y z ∧ V.atPair G y b at ar
    have read (b : V.obj) : V.mem b a ↔ ∃ y, V.mem y H ∧ V.mem y z ∧ V.atPair G y b :=
      (ar _).trans ⟨And.right,fun h => by
        obtain ⟨y,yh,yz,gy⟩ := h
        exact ⟨(pair_domain gm gy).2,y,yh,yz,gy⟩⟩
    have absent : ∀ b, ¬ V.atPair G z b := fun _ gb => zk (pair_domain gm gb).1
    exact zk ((kr _).mpr ⟨a,em_collapse_extend p zh absent down read⟩)
  have same : K = H := V.laws.ext _ _ (fun x => ⟨kh x,hk x⟩)
  subst K
  refine ⟨T,G,gm,go,?_,fun x xh => (p _ _ (gm.2 x xh).2).2.2⟩
  intro a at' b ba
  obtain ⟨x,xh,rfl⟩ := go _ at'
  obtain ⟨_,_,_,gb⟩ := ((p _ _ (gm.2 _ xh).2).2.2 b).mp ba
  exact (pair_domain gm gb).2

/-- Extensionality on the restricted membership relation turns this very
graph into an isomorphism onto its transitive image. -/
theorem sharp_actual_em_mostowski {H : V.obj}
    (sep : ∀ x y, V.mem x H → V.mem y H → x ≠ y → ∃ z, V.mem z H ∧
      ((V.mem z x ∧ ¬ V.mem z y) ∨ (V.mem z y ∧ ¬ V.mem z x))) :
    ∃ T F, V.Map F H T ∧ V.Onto F H T ∧ V.InjOn F H ∧ V.isTrans T ∧
      ∀ x y, V.mem x H → V.mem y H → (V.mem (V.app F x) (V.app F y) ↔ V.mem x y) := by
  obtain ⟨T,F,fm,fo,tr,eq⟩ := sharp_actual_em_membership_collapse V H
  have inj : V.InjOn F H := by
    intro x y xh yh same
    apply Classical.byContradiction
    intro ne
    obtain ⟨D,d⟩ := V.cut H (V.env F)
      (fun s => ∃ y a, V.atPair (s 1) (s 0) a ∧ V.atPair (s 1) y a ∧ y ≠ s 0) (by int16410)
    change ∀ u, V.mem u D ↔ V.mem u H ∧
      ∃ v a, V.atPair F u a ∧ V.atPair F v a ∧ v ≠ u at d
    have xd := (d _).mpr ⟨xh,y,_,(fm.2 _ xh).2,same.symm ▸ (fm.2 _ yh).2,Ne.symm ne⟩
    obtain ⟨u,ud,least⟩ := V.laws.foundation D (nonempty_set xd)
    obtain ⟨uh,v,a,fu,fv,vu⟩ := (d u).mp ud
    have vh := (pair_domain fm fv).1
    have align (z w b : V.obj) (zh : V.mem z H) (zu : V.mem z u)
        (fz : V.atPair F z b) (fw : V.atPair F w b) : z = w := by
      apply Classical.byContradiction
      intro zw
      exact least _ zu ((d z).mpr ⟨zh,w,b,fz,fw,Ne.symm zw⟩)
    have uv := (map_at fm fu).trans (map_at fm fv).symm
    obtain ⟨z,zh,side⟩ := sep _ _ uh vh (Ne.symm vu)
    rcases side with ⟨zu,zv⟩|⟨zv,zu⟩
    · have h := (eq _ uh _).mpr ⟨z,zh,zu,(fm.2 _ zh).2⟩
      obtain ⟨w,_,wv,fw⟩ := (eq _ vh _).mp (uv ▸ h)
      exact zv ((align _ _ _ zh zu (fm.2 _ zh).2 fw).symm ▸ wv)
    · have h := (eq _ vh _).mpr ⟨z,zh,zv,(fm.2 _ zh).2⟩
      obtain ⟨w,wh,wu,fw⟩ := (eq _ uh _).mp (uv.symm ▸ h)
      exact zu ((align _ _ _ wh wu fw (fm.2 _ zh).2) ▸ wu)
  refine ⟨T,F,fm,fo,inj,tr,?_⟩
  intro x y xh yh
  refine (eq _ yh _).trans ⟨?_,?_⟩
  · rintro ⟨z,zh,zy,fz⟩
    exact inj _ _ zh xh (map_at fm fz) ▸ zy
  · exact fun xy => ⟨x,xh,xy,(fm.2 _ xh).2⟩

end IU13B2.Dyadic.InternalTree.Loom
