import IU13BNativeRule5QuotientBinary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Labels
variable {V : ZFCModel.{0}}

def Diff (V : ZFCModel.{0}) (z x y : V.obj) :=
  (V.mem z x ∧ ¬ V.mem z y) ∨ (V.mem z y ∧ ¬ V.mem z x)

private def SeparateIn (V : ZFCModel.{0}) (X f g w : V.obj) :=
  ∀ i, V.mem i X → ∀ x, V.mem x X → ∀ y, V.mem y X →
    DeriveEdge V X f i x → DeriveEdge V X g i y → x ≠ y →
      ∃ z, V.mem z X ∧ DeriveEdge V X w i z ∧ Diff V z x y

private theorem separate_adm (V : ZFCModel.{0}) :
    Emb.Adm V (fun X q => SeparateIn V X (q 0) (q 1) (q 2)) := by
  have f := derive_edge_adm V 0 3 4 (by decide) (by decide) (by decide)
  have g := derive_edge_adm V 1 3 5 (by decide) (by decide) (by decide)
  have w := derive_edge_adm V 2 3 6 (by decide) (by decide) (by decide)
  have x := Emb.member V 6 4
  have y := Emb.member V 6 5
  have some := (w.and ((x.and y.neg).or (y.and x.neg))).some 6
  exact (((f.imp (g.imp ((Emb.equal V 4 5).neg.imp some))).all 5).all 4).all 3

private theorem difference {A x y : V.obj} (ta : V.isTrans A)
    (xa : V.mem x A) (ya : V.mem y A) (ne : x ≠ y) : ∃ z, V.mem z A ∧ Diff V z x y := by
  apply Classical.byContradiction
  intro none
  apply ne
  apply V.laws.ext
  intro z
  constructor
  · intro zx
    exact Classical.byContradiction fun zy => none ⟨_,ta _ xa _ zx,.inl ⟨zx,zy⟩⟩
  · intro zy
    exact Classical.byContradiction fun zx => none ⟨_,ta _ ya _ zy,.inr ⟨zy,zx⟩⟩

/-- Internal selection of a member separating two values on a common
argument. Transfer gives the same guarantee at non-image arguments. -/
theorem separate_coordinate {δ H τ f g A X Y j : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (kr : V.mem τ (V.app H δ)) (ar : V.mem A (V.app H δ))
    (ta : V.isTrans A) (fm : V.Map f τ A) (gm : V.Map g τ A)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) :
    ∃ w, V.Map w τ A ∧
      ∀ i x y, V.mem i Y → V.atPair (V.app j f) i x → V.atPair (V.app j g) i y → x ≠ y →
        ∃ z, V.atPair (V.app j w) i z ∧ Diff V z x y := by
  obtain ⟨r,t⟩ := V.relate τ A (push f (V.env g))
    (fun q => ∀ x y, V.atPair (q 2) (q 0) x → V.atPair (q 3) (q 0) y →
      x ≠ y → Diff V (q 1) x y) (by unfold Diff; sets16410)
  change V.Rel τ A r (fun i z => ∀ x y, V.atPair f i x → V.atPair g i y →
    x ≠ y → Diff V z x y) at t
  obtain ⟨w,wm,rows⟩ := select t (by
    intro i ik
    rcases Classical.em (V.app f i = V.app g i) with eq|ne
    · refine ⟨_,(fm.2 _ ik).1,?_⟩
      intro x y fx gy n
      exact (n ((map_at fm fx).symm.trans (eq.trans (map_at gm gy)))).elim
    · obtain ⟨z,za,diff⟩ := difference ta (fm.2 _ ik).1 (gm.2 _ ik).1 ne
      refine ⟨z,za,?_⟩
      intro x y fx gy _
      rwa [← map_at fm fx,← map_at gm gy])
  have fx := inc _ (rank_map_mem d h kr ar fm)
  have gx := inc _ (rank_map_mem d h kr ar gm)
  have wx := inc _ (rank_map_mem d h kr ar wm)
  have src : SeparateIn V X f g w := by
    intro i ix x xx y yx f' g' ne
    have fi := (derive_edge_iff tx fx ix xx).mp f'
    have gi := (derive_edge_iff tx gx ix yx).mp g'
    have ik := (pair_domain fm fi).1
    have zx := tx _ (inc _ ar) _ (wm.2 _ ik).1
    exact ⟨_,zx,(derive_edge_iff tx wx ix zx).mpr (wm.2 _ ik).2,rows _ ik _ _ fi gi ne⟩
  have target := (e.transfer3 (separate_adm V) fx gx wx).mp src
  refine ⟨w,wm,?_⟩
  intro i x y iy f' g' ne
  have xy := derived_edge_mem ty (e.1.2 _ fx).1 f'
  have yy := derived_edge_mem ty (e.1.2 _ gx).1 g'
  obtain ⟨z,zy,atZ,diff⟩ := target i iy x xy y yy
    ((derive_edge_iff ty (e.1.2 _ fx).1 iy xy).mpr f')
    ((derive_edge_iff ty (e.1.2 _ gx).1 iy yy).mpr g') ne
  exact ⟨z,(derive_edge_iff ty (e.1.2 _ wx).1 iy zy).mp atZ,diff⟩

end IU13B1.RankClock.Rule5.Labels
