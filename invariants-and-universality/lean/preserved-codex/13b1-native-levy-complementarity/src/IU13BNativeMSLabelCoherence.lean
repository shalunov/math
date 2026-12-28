import IU13BNativeMSLabelMeasure

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_sort_inclusion {Q Q' R R' i i' f f' : M.obj}
    (io : M.isTrans i) (sub : M.sub Q Q') (fm : M.Map f Q i) (fi : M.InjOn f Q) (fo : M.Onto f Q i)
    (fm' : M.Map f' Q' i')
    (ord : ∀ a b, M.mem a Q → M.mem b Q →
      (M.mem (M.app f a) (M.app f b) ↔ M.atPair R a b))
    (ord' : ∀ a b, M.mem a Q' → M.mem b Q' →
      (M.mem (M.app f' a) (M.app f' b) ↔ M.atPair R' a b))
    (edges : ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b → M.atPair R' a b) :
    ∃ e, M.Map e i i' ∧ IncreasingSelector M i e ∧
      ∀ a, M.mem a Q → M.app e (M.app f a) = M.app f' a := by
  obtain ⟨E,r⟩ := M.relate i i' (push f (M.env f'))
    (fun s => ∃ x, M.atPair (s 2) x (s 0) ∧ M.atPair (s 3) x (s 1)) (by sets16410)
  change M.Rel i i' E (fun a b => ∃ x, M.atPair f x a ∧ M.atPair f' x b) at r
  obtain ⟨em,er⟩ := r.map (by
    intro a ai
    obtain ⟨x,xQ,eq⟩ := fo _ ai
    have y := fm'.2 _ (sub _ xQ)
    refine ⟨_,y.1,⟨_,eq ▸ (fm.2 _ xQ).2,y.2⟩,?_⟩
    rintro b _ ⟨x',fx',fb⟩
    have x'Q := (pair_domain fm fx').1
    have ex := fi _ _ xQ x'Q (eq.trans (map_at fm fx').symm)
    exact (map_at fm' (ex.symm ▸ fb)).symm)
  have read a (ha : M.mem a Q) : M.app E (M.app f a) = M.app f' a := by
    obtain ⟨x,hx,xx⟩ := er _ (fm.2 _ ha).1
    have ex := fi _ _ ((pair_domain fm hx).1) ha (map_at fm hx)
    exact (map_at fm' (ex ▸ xx)).symm
  refine ⟨E,em,fun a b bi ab => ?_,read⟩
  have ia : M.mem a i := io _ bi _ ab
  obtain ⟨x,hx,rfl⟩ := fo _ ia
  obtain ⟨y,hy,rfl⟩ := fo _ bi
  rw [read _ hx,read _ hy]
  exact (ord' _ _ (sub _ hx) (sub _ hy)).mpr
    (edges _ _ hx hy ((ord _ _ hx hy).mp ab))

theorem label_measure_map_square {X X' Y Y' μ μ' ν ν' p p' e s : M.obj}
    (em : M.Map e X' X) (sm : M.Map s Y' Y) (pm : M.Map p X Y) (pm' : M.Map p' X' Y')
    (lower : MeasuresBy M X Y μ ν p) (upper : MeasuresBy M X' Y' μ' ν' p')
    (vert : MeasuresBy M X' X μ' μ e)
    (comm : ∀ t, M.mem t X' → M.app s (M.app p' t) = M.app p (M.app e t)) :
    MeasuresBy M Y' Y ν' ν s := by
  intro D C dY eq
  obtain ⟨A,hA⟩ := M.cut X (push p (M.env D))
    (fun q => ∃ b, M.atPair (q 1) (q 0) b ∧ M.mem b (q 2)) (by sets16410)
  change ∀ a, M.mem a A ↔ M.mem a X ∧ ∃ b, M.atPair p a b ∧ M.mem b D at hA
  obtain ⟨B,hB⟩ := M.cut X' (push e (M.env A))
    (fun q => ∃ b, M.atPair (q 1) (q 0) b ∧ M.mem b (q 2)) (by sets16410)
  change ∀ a, M.mem a B ↔ M.mem a X' ∧ ∃ b, M.atPair e a b ∧ M.mem b A at hB
  have q1 a (ax : M.mem a X') : M.mem a B ↔ M.mem (M.app p (M.app e a)) D := by
    have ex := em.2 _ ax
    have px := pm.2 _ ex.1
    constructor
    · intro ab
      obtain ⟨_,b,eb,ba⟩ := (hB a).mp ab
      obtain ⟨_,c,pc,cd⟩ := (hA b).mp ba
      rw [←map_at em eb] at pc
      exact (map_at pm pc).symm ▸ cd
    · intro pd
      exact (hB _).mpr ⟨ax,_,ex.2,(hA _).mpr ⟨ex.1,_,px.2,pd⟩⟩
  have q2 a : M.mem a B ↔ M.mem a X' ∧ ∃ b, M.atPair p' a b ∧ M.mem b C := by
    constructor
    · intro ab
      have ax := ((hB _).mp ab).1
      have py := pm'.2 _ ax
      have sy := sm.2 _ py.1
      have sd := (comm _ ax).symm ▸ (q1 _ ax).mp ab
      exact ⟨ax,_,py.2,(eq _).mpr ⟨py.1,_,sy.2,sd⟩⟩
    · rintro ⟨ax,b,pb,bc⟩
      obtain ⟨_,t,st,td⟩ := (eq b).mp bc
      rw [←map_at pm' pb] at st
      exact (q1 _ ax).mpr (comm _ ax ▸ ((map_at sm st).symm ▸ td))
  exact (upper _ _ (fun b bc => ((eq b).mp bc).1) q2).symm.trans
    ((vert _ _ (fun a aa => ((hA a).mp aa).1) hB).trans (lower _ _ dY hA))

end IU13B1.Large
