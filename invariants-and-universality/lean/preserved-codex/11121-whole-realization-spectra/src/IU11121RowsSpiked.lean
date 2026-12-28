import IU11121RowsNoExtreme
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def PinnedAt (V : ZFCModel.{0}) (i s r z f : V.obj) :=
  V.Map f i i ∧ (∀ x, V.mem x s → V.app f x = V.app r x) ∧
    ∀ x, V.mem x i → ¬ V.mem x s → V.app f x = z

theorem pin_point (pg : PartialGraph V k i X Y s r) (mz : V.mem z i) :
    ∃ f, PinnedAt V i s r z f := by
  obtain ⟨A,hA⟩ := V.relate i i (push s (push r (V.env z)))
    (fun u => (V.mem (u 0) (u 2) ∧ V.atPair (u 3) (u 0) (u 1)) ∨
      (¬ V.mem (u 0) (u 2) ∧ u 1 = u 4)) (by int16410)
  have mr := pg.2.2.2.2.2.2.1
  obtain ⟨f,mf,ev⟩ := select hA (by
    intro x _
    by_cases m : V.mem x s
    · exact ⟨_,(mr.2 _ m).1,.inl ⟨m,(mr.2 _ m).2⟩⟩
    exact ⟨_,mz,.inr ⟨m,rfl⟩⟩)
  refine ⟨_,mf,fun x m => ?_,fun x mx no => ?_⟩
  · exact (ev _ (pg.2.2.2.2.1 _ m)).elim (fun h => (map_at mr h.2).symm) fun h => (h.1 m).elim
  exact (ev x mx).elim (fun h => (no h.1).elim) fun h => h.2

theorem plane_sides (law : Law V i b μ p d ρ) :
    FirstMarginal V.toSets b i μ ρ ∧
      ∀ a, V.mem a b → ∃ t, ProdSet V.toSets i a t ∧ V.app ρ t = V.app μ a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,plane⟩ := law.2.2.2.2
  exact ⟨plane.2.2.2.2.1,plane.2.2.2.2.2.1⟩

theorem pin_graph (law : Law V i b μ p d ρ) (pg : PartialGraph V k i X Y s r)
    (geom : PlaneGeometry V k d ρ X Y) (pin : PinnedAt V i s r z f) :
    Graph V.toSets i b i p d μ f ρ := by
  refine ⟨law.2.2.1,(plane_sides law).1,?_⟩
  intro a ma no
  by_contra ne
  obtain ⟨n,mn,h⟩ := (geom _ ma).2 ne
  have m := (pg.2.2.2.2.2.1 _).mpr ⟨_,mn,rfl⟩
  refine no ⟨_,(pg.1.2 n mn).1,?_⟩
  rw [pin.2.1 _ m,pg.2.2.2.2.2.2.2.2 _ mn]
  exact h

theorem graph_null_trace (sig : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d)
    (mf : V.Map f i i) (gn : Graph V.toSets i b i p d μ f ν) (ma : V.mem a d)
    (ae : AE V.toSets i b μ (fun x => ¬ V.atPair a x (V.app f x))) :
    V.app ν a = V.empty := by
  obtain ⟨w,mw,zw,no⟩ := ae
  obtain ⟨t,ct,eq⟩ := gn.2.1 _ mw
  apply split_null V.laws gn.1 ma (prod.2.2.1 _ ⟨_,_,mw,sig.2.1,ct⟩) (eq.trans zw)
  intro u mu dif
  apply gn.2.2 _ mu
  rintro ⟨x,mx,h⟩
  obtain ⟨hit,off⟩ := (dif _).mp h
  exact no _ mx (fun m => off ((prod_mem ct).mpr ⟨m,(mf.2 _ mx).1⟩)) hit

theorem pin_extreme (law : Law V i b μ p d ρ) (pg : PartialGraph V k i X Y s r)
    (geom : PlaneGeometry V k d ρ X Y) (pin : PinnedAt V i s r z f)
    (ex : Extreme V.toSets d (Graph V.toSets i b i p d μ f) ν) (ma : V.mem a d)
    (off : ∀ x, V.mem x i → ¬ V.atPair a x z) : V.app ν a = V.empty := by
  obtain ⟨u,mu,zu,thin⟩ := extreme_thin law.1.1 law.2.1 ex
  apply split_null V.laws ex.1.1 ma mu zu
  intro t mt dif
  have hit : ThinEvent V i t := by
    intro x y w mx my mw xy xw
    have sub : V.sub t (omitE V p u) := by
      intro j m
      obtain ⟨ja,ju⟩ := (dif j).mp m
      exact (onO _ _ _ _).mpr ⟨event_subset ex.1.1.1 ma j ja,ju⟩
    exact thin _ _ _ mx my mw (sub _ xy) (sub _ xw)
  have na := law_atomless law
  obtain ⟨e,me,ze,cover⟩ := remove_pair_hits law.1 na pg (pair_geometry law geom) mt
    ⟨_,sigma_empty law.1.2.1.1,law.1.2.1.2.2.2.1,fun _ m _ => thin_null law.1.2.1 na hit m⟩
  refine graph_null_trace law.1.2.1.1 law.2.1 pin.1 ex.1 mt ⟨e,me,ze,?_⟩
  intro x mx no h
  by_cases m : V.mem x s
  · rw [pin.2.1 _ m] at h
    exact no (cover x m h)
  rw [pin.2.2 _ mx m] at h
  exact off x mx ((dif _).mp h).1

end
end IU11121.Spectra.FreshRows
