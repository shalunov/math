import MomentSupport1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D G : GroupCode M) {Q R f g w T U p P a Z τ σ d i j L x : M.obj}

def CoordinateLaw (M : ZFCModel.{0}) (f L i x y u v : M.obj) :=
  let val := fun z => M.app (M.app L z) i
  let pair := joinVal M f (val u) (val v)
  M.sub (joinVal M f (val x) (val y)) (joinVal M f pair pair)

theorem moment_law (r : Records M Q R f g w P a Z) (s : Restricted D M.K Z)
    (l : ScalesRecords D R Z τ) (ha : M.mem a R) (m : MomentRows D R Z P L)
    {x y} (hx : M.mem x D.carrier) (hy : M.mem y D.carrier) (hi : M.mem i Z) :
    CoordinateLaw M f L i x y (joinVal M τ a (D.prod x y))
      (joinVal M τ a (D.prod x (D.inverse y))) := by
  obtain ⟨J,ρ,b,rfl,_,_,_,law⟩ := (r _).mp hi
  have iy := inverse_mem D hy
  have u := product_mem D hx hy
  have v := product_mem D hx iy
  have ev (z) (hz : M.mem z D.carrier) := ((s.sections _).mp hz).2.1 J _ hi
  unfold CoordinateLaw
  dsimp only
  rw [m.read _ hx _ _ _ hi,m.read _ hy _ _ _ hi,m.read _ (l.1.mem D ha u) _ _ _ hi,
    m.read _ (l.1.mem D ha v) _ _ _ hi,l.2 _ _ ha u _ _ _ hi,l.2 _ _ ha v _ _ _ hi]
  unfold recordAt
  rw [s.product _ _ hx hy _ _ hi,s.product _ _ hx iy _ _ hi,s.inverse _ hy _ _ hi]
  exact law _ _ (ev _ hx) (ev _ hy)

theorem moment_axis (e : Exponent M Q R T U p f P) (r : Records M Q R f g w P a Z)
    (s : Restricted D M.K Z) (m : MomentRows D R Z P L)
    (h : M.mem (recordAt G σ d) Z) (k : Axis D G Z (M.ordered σ d) j)
    (hx : M.mem x G.carrier) :
    M.app (M.app L (M.app j x)) (recordAt G σ d) = M.app P (M.app d x) ∧
    ∀ i, M.mem i Z → i ≠ recordAt G σ d → M.app (M.app L (M.app j x)) i = Q := by
  have v := (k.embedding.1.1.2 _ hx).1
  constructor
  · rw [m.read _ v _ _ _ h]
    unfold recordAt
    rw [k.here _ hx]
  intro i hi ne
  obtain ⟨J,ρ,b,rfl,_⟩ := (r _).mp hi
  exact (moment_zero D J e r s m v hi).mpr (k.away _ hx _ _ hi ne)

end IU1796.History
