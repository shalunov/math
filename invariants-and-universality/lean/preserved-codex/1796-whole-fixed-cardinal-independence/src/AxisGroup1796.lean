import SmallAxes1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {G H : GroupCode M} {W a F : M.obj}

structure BasisGroup (G H : GroupCode M) (W a F : M.obj) : Prop extends PowerAlgebra G H W where
  size : M.AtMost H.carrier M.K
  axes : M.Map F W H.carrier
  diag : ∀ i, M.mem i W → M.app (M.app F i) i = a
  off : ∀ i j, M.mem i W → M.mem j W → j ≠ i → M.app (M.app F i) j = G.id

theorem basis_group (G : GroupCode M) (ha : M.mem a G.carrier) (w : M.AtMost W M.K) :
    ∃ H : GroupCode M, ∃ F, BasisGroup G H W a F := by
  obtain ⟨H,g,full⟩ := product_functions G W
  obtain ⟨r,h⟩ := M.relate W H.carrier (push a (push G.id (M.env W)))
    (fun s => ∀ j, M.mem j (s 4) →
      (j = s 0 → M.atPair (s 1) j (s 2)) ∧ (j ≠ s 0 → M.atPair (s 1) j (s 3))) (by sets16410)
  change M.Rel W H.carrier r (fun i f => ∀ j, M.mem j W →
    (j = i → M.atPair f j a) ∧ (j ≠ i → M.atPair f j G.id)) at h
  obtain ⟨F,m,o⟩ := ZFCModel.select h (fun i _ => by
    obtain ⟨R,e⟩ := M.relate W G.carrier (push i (push a (M.env G.id)))
      (fun s => (s 0 = s 2 → s 1 = s 3) ∧ (s 0 ≠ s 2 → s 1 = s 4)) (by sets16410)
    change M.Rel W G.carrier R (fun j z => (j = i → z = a) ∧ (j ≠ i → z = G.id)) at e
    obtain ⟨x,mx,t⟩ := ZFCModel.select e (fun j _ => by
      by_cases d : j = i
      · exact ⟨_,ha,fun _ => rfl,fun f => (f d).elim⟩
      exact ⟨_,G.unit_mem,fun f => (d f).elim,fun _ => rfl⟩)
    exact ⟨_,full _ mx,fun j hj => ⟨fun eq => (t j hj).1 eq ▸ (mx.2 _ hj).2,
      fun ne => (t j hj).2 ne ▸ (mx.2 _ hj).2⟩⟩)
  obtain ⟨J,d,size,axes⟩ := small_subgroup m w
  have p : PowerAlgebra G J W := by
    refine ⟨fun _ u => g.map _ (d.sub _ u),?_,?_,?_⟩
    · rw [d.unit]
      exact g.unit
    · intro x hx i hi
      rw [d.inv _ hx]
      exact g.inv _ (d.sub _ hx) _ hi
    intro x y hx hy i hi
    rw [d.prod _ _ hx hy]
    exact g.mul _ _ (d.sub _ hx) (d.sub _ hy) _ hi
  exact ⟨J,F,p,size,axes,fun _ hi => map_at (g.map _ (m.2 _ hi).1) ((o _ hi _ hi).1 rfl),
    fun _ _ hi hj n => map_at (g.map _ (m.2 _ hi).1) ((o _ hi _ hj).2 n)⟩

theorem power_projection (g : PowerAlgebra G H W) {i : M.obj} (hi : M.mem i W) :
    ∃ f, Hom H G f ∧ (∀ x, M.mem x H.carrier → M.app f x = M.app x i) ∧
      ∀ x, M.mem x H.carrier → M.app f (H.inverse x) = G.inverse (M.app f x) := by
  obtain ⟨r,h⟩ := M.relate H.carrier G.carrier (M.env i)
    (fun s => M.atPair (s 0) (s 2) (s 1)) (by sets16410)
  change M.Rel H.carrier G.carrier r (fun x y => M.atPair x i y) at h
  obtain ⟨f,m,v⟩ := ZFCModel.select h (fun _ hx => ⟨_,(g.map _ hx).2 _ hi⟩)
  have e (x) (hx : M.mem x H.carrier) := (map_at (g.map _ hx) (v _ hx)).symm
  refine ⟨_,⟨m,(e _ H.unit_mem).trans (g.unit _ hi),?_⟩,e,?_⟩
  · intro x y hx hy
    rw [e _ (group_product (H := H) hx hy),g.mul _ _ hx hy _ hi,e _ hx,e _ hy]
  intro x hx
  rw [e (H.inverse x) (H.unary.2 _ hx).1,g.inv _ hx _ hi,e _ hx]

theorem power_laws {L : M.obj} (g : PowerAlgebra G H W) (u : Satisfies G L) :
    Satisfies H L := by
  intro n v s p hn hv hs a l x ma ml t r
  apply map_unique (g.map _ (word_mem r)) (g.map _ H.unit_mem)
  intro i hi
  obtain ⟨f,h,e,j⟩ := power_projection g hi
  obtain ⟨A,m,eq⟩ := precompose ma h.1
  obtain ⟨B,k,b,y⟩ := push_word H G h j hn hv ma ml t r m eq
  rw [← e _ (word_mem r),g.unit _ hi]
  exact u _ _ _ p hn hv hs A B _ m k b y

theorem power_commutes (g : PowerAlgebra G H W) (u : Abelian G) : Abelian H := by
  intro x y hx hy
  apply map_unique (g.map _ (group_product (H := H) hx hy)) (g.map _ (group_product (H := H) hy hx))
  intro i hi
  rw [g.mul _ _ hx hy _ hi,g.mul _ _ hy hx _ hi]
  exact u _ _ ((g.map _ hx).2 _ hi).1 ((g.map _ hy).2 _ hi).1

end IU1796.Lower
