import WeightCenters1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

theorem restrict_graph {A B S T f : M.obj} (mf : M.Map f A B)
    (sub : M.sub S A) (into : ∀ x, M.mem x S → M.mem (M.app f x) T) :
    ∃ g, M.Map g S T ∧ ∀ x, M.mem x S → M.app g x = M.app f x := by
  obtain ⟨r,hr⟩ := M.relate S T (M.env f)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  obtain ⟨g,hg,h⟩ := ZFCModel.select hr
    (fun x hx => ⟨_,into x hx,(mf.2 _ (sub x hx)).2⟩)
  exact ⟨g,hg,fun x hx => (map_at mf (h x hx)).symm⟩

structure Restriction (D : GroupCode M) : Prop where
  sub : M.sub D.carrier G.carrier
  unit : D.id = G.id
  prod : ∀ x y, M.mem x D.carrier → M.mem y D.carrier → D.prod x y = G.prod x y
  inv : ∀ x, M.mem x D.carrier → D.inverse x = G.inverse x

/-- Both operations of the small subgroup are actual sets in M. -/
theorem hull_group {S : M.obj} (h : DenseHull.HullSet G t S) :
    ∃ D : GroupCode M, D.carrier = S ∧ Restriction G D := by
  obtain ⟨P,p⟩ := M.cartesian S S
  obtain ⟨T,q,m⟩ := G.binary
  have sub : M.sub P T := by
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp hz
    exact (q _).mpr ⟨x,y,h.subset _ hx,h.subset _ hy,rfl⟩
  have into : ∀ z, M.mem z P → M.mem (M.app G.mul z) S := by
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp hz
    exact h.product G hx hy
  obtain ⟨f,hf,pf⟩ := restrict_graph m sub into
  obtain ⟨g,hg,pg⟩ := restrict_graph G.unary h.subset (T := S) (fun _ => h.inverse G)
  have eq (x y) (hx : M.mem x S) (hy : M.mem y S) :
      M.productAt f x y = G.prod x y := pf _ ((p _).mpr ⟨x,y,hx,hy,rfl⟩)
  have mem (x y) (hx : M.mem x S) (hy : M.mem y S) :
      M.mem (M.productAt f x y) S := (hf.2 _ ((p _).mpr ⟨x,y,hx,hy,rfl⟩)).1
  have ass (x y z) (hx : M.mem x S) (hy : M.mem y S) (hz : M.mem z S) :
      M.productAt f (M.productAt f x y) z = M.productAt f x (M.productAt f y z) := by
    rw [eq _ _ (mem _ _ hx hy) hz,eq _ _ hx (mem _ _ hy hz),eq _ _ hx hy,eq _ _ hy hz]
    exact G.assoc _ _ _ (h.subset _ hx) (h.subset _ hy) (h.subset _ hz)
  have unit (x) (hx : M.mem x S) :
      M.productAt f G.id x = x ∧ M.productAt f x G.id = x := by
    rw [eq _ _ h.unit hx,eq _ _ hx h.unit]
    exact G.unit_law x (h.subset x hx)
  have inv (x) (hx : M.mem x S) :
      M.productAt f (M.app g x) x = G.id ∧ M.productAt f x (M.app g x) = G.id := by
    rw [eq _ _ (hg.2 _ hx).1 hx,eq _ _ hx (hg.2 _ hx).1,pg _ hx]
    exact G.inv_law x (h.subset x hx)
  exact ⟨⟨S,f,G.id,g,h.unit,⟨P,p,hf⟩,hg,ass,unit,inv⟩,rfl,h.subset,rfl,eq,pg⟩

theorem inclusion {D : GroupCode M} (h : Restriction G D) :
    ∃ ι, Embedding D G ι ∧ ∀ x, M.mem x D.carrier → M.app ι x = x := by
  obtain ⟨q,hq⟩ := M.relate D.carrier G.carrier (M.env D.id)
    (fun s => s 1 = s 0) (by sets16410)
  obtain ⟨ι,m,e⟩ := ZFCModel.select hq (fun x hx => ⟨x,h.sub x hx,rfl⟩)
  change ∀ x, M.mem x D.carrier → M.app ι x = x at e
  refine ⟨ι,⟨⟨m,(e _ D.unit_mem).trans h.unit,?_⟩,?_⟩,e⟩
  · intro x y hx hy
    rw [e _ (product_mem D hx hy),e _ hx,e _ hy]
    exact h.prod x y hx hy
  · intro x y hx hy he
    exact (e _ hx).symm.trans (he.trans (e _ hy))

end IU1796.Ground
