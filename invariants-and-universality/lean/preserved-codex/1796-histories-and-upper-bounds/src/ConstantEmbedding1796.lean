import FullRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G D E : GroupCode M) {Q R d b z U f P N j l t u e σ τ θ : M.obj}

theorem SequentialPower.constants (s : SequentialPower G D E Q R z d U l b t j e u) :
    ∃ a, M.Map a G.carrier D.carrier ∧
      ∀ x, M.mem x G.carrier → ∀ i, M.mem i M.omega → M.app (M.app a x) i = x := by
  obtain ⟨H,h⟩ := M.relate G.carrier D.carrier (M.env U)
    (fun r => ∀ i x, M.atPair (r 1) i x → x = r 0) (by sets16410)
  change M.Rel G.carrier D.carrier H (fun x y => ∀ i a, M.atPair y i a → a = x) at h
  obtain ⟨a,m,p⟩ := ZFCModel.select h (fun x hx => by
    obtain ⟨g,k,v⟩ := constant_graph M.omega hx
    obtain ⟨r,j⟩ := (s.base.cut G hx).finite
    have bound : BoundedRow M U d g := by
      refine ⟨r,M.omega,s.filter.ultra.top,?_⟩
      intro i hi
      rw [v _ hi]
      exact j
    exact ⟨g,(s.full _).mpr ⟨k,bound⟩,fun _ _ q =>
      (map_at k q).symm.trans (v _ (pair_domain k q).1)⟩)
  exact ⟨a,m,fun _ hx _ hi => p _ hx _ _ ((s.alg.map _ (m.2 _ hx).1).2 _ hi).2⟩

theorem SequentialPower.embedding (s : SequentialPower G D E Q R z d U l b t j e u)
    (src : Action G R σ) (a : PointScalars D R σ τ M.omega) (v : PushAction D E R τ θ j)
    (defi : Definite G Q d) : ∃ i, LinearCopy G E R σ θ d e i := by
  obtain ⟨c,m,h⟩ := s.constants G D E
  have p := s.alg
  have r := s.quotient
  obtain ⟨i,n,w⟩ := post m r.reps.map
  have c' {x} (hx : M.mem x G.carrier) := (m.2 _ hx).1
  have len (x) (hx : M.mem x G.carrier) : M.app e (M.app i x) = M.app d x := by
    rw [w _ hx,s.length _ (c' hx)]
    refine s.limit.exact_value s.base.add.1 s.base.line s.filter.ultra (c' hx)
      (s.base.norm.2 _ hx).1 ⟨M.omega,s.filter.ultra.top,?_⟩
    intro k hk
    rw [h _ hx _ hk]
  have hom : Hom G E i := by
    refine ⟨n,?_,?_⟩
    · rw [w _ G.unit_mem,← r.hom.2.1]
      exact congrArg (M.app j) (map_unique (p.map _ (c' G.unit_mem)) (p.map _ D.unit_mem)
        (fun _ k => (h _ G.unit_mem _ k).trans (p.unit _ k).symm))
    · intro x y hx hy
      have k := product_mem G hx hy
      rw [w _ k,w _ hx,w _ hy,← r.hom.2.2 _ _ (c' hx) (c' hy)]
      apply congrArg (M.app j)
      apply map_unique (p.map _ (c' k)) (p.map _ (product_mem D (c' hx) (c' hy)))
      intro n hn
      rw [h _ k _ hn,p.mul _ _ (c' hx) (c' hy) _ hn,h _ hx _ hn,h _ hy _ hn]
  refine ⟨i,⟨hom,injective_by_length G E hom s.norm defi len⟩,?_,len⟩
  intro α x ha hx
  have k := src.mem G ha hx
  rw [w _ k,w _ hx,v.2 _ _ ha (c' hx)]
  apply congrArg (M.app j)
  apply map_unique (p.map _ (c' k)) (p.map _ (a.1.mem D ha (c' hx)))
  intro n hn
  rw [h _ k _ hn,a.2 _ _ ha (c' hx) _ hn,h _ hx _ hn]

end IU1796.History
