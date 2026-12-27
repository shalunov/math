import CopyActions1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G J : GroupCode M) {Q R f g w σ d i τ b Z P a : M.obj}

theorem copy_norm_space (h : Copy G J i) (n : NormSpace G Q R f g w σ d)
    (k : Definite G Q d) (s : Action J R τ) (m : M.Map b J.carrier R)
    (v : LinearCopy G J R σ τ d b i) :
    NormSpace J Q R f g w τ b ∧ Definite J Q b := by
  refine ⟨⟨n.coeff,(copy_abelian G h).mp n.abelian,⟨n.norm.line,n.norm.add,m,?_,?_,?_⟩,
    s,copy_scalar_laws G J h n v,?_⟩,?_⟩
  · rw [← h.unit,v.length _ G.unit_mem,n.norm.zero]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := h.onto _ hx
    rw [← h.inv _ hy,v.length _ (inverse_mem G hy),v.length _ hy,n.norm.symm _ hy]
  · intro x y hx hy
    obtain ⟨r,hr,rfl⟩ := h.onto _ hx
    obtain ⟨t,ht,rfl⟩ := h.onto _ hy
    rw [← h.prod _ _ hr ht,v.length _ (product_mem G hr ht),v.length _ hr,v.length _ ht]
    exact n.norm.triangle _ _ hr ht
  · intro a x ha hx
    obtain ⟨y,hy,rfl⟩ := h.onto _ hx
    rw [← v.scalar _ _ ha hy,v.length _ (n.action.mem G ha hy),v.length _ hy,
      n.homogeneous _ _ ha hy]
  · intro x hx e
    obtain ⟨y,hy,rfl⟩ := h.onto _ hx
    rw [v.length _ hy] at e
    rw [k _ hy e,h.unit]

/-- The set of records does not depend on a guest. No completeness
    hypothesis is needed to put an entire space on the roster. -/
theorem Records.accept (r : Records M Q R f g w P a Z) (cp : M.CountablePower M.K)
    (ha : M.mem a R) (n : NormSpace G Q R f g w σ d) (k : Definite G Q d)
    (den : DensityLE G d M.K) (l : MidpointLaw G d f P σ a) :
    ∃ J : GroupCode M, ∃ τ b i, M.mem (recordAt J τ b) Z ∧
      Copy G J i ∧ LinearCopy G J R σ τ d b i := by
  obtain ⟨J,i,sub,h⟩ := ordinal_copy G (density_size G cp n.norm k n.abelian den)
  obtain ⟨τ,b,s,m,v⟩ := copy_actions G J h n.action n.norm.norm
  obtain ⟨n',k'⟩ := copy_norm_space G J h n k s m v
  refine ⟨J,τ,b,i,(r.read J).mpr ⟨sub,n',k',?_⟩,h,v⟩
  intro u y hu hy
  obtain ⟨x,hx,rfl⟩ := h.onto _ hu
  obtain ⟨z,hz,rfl⟩ := h.onto _ hy
  exact (v.midpoint G J n.action ha hx hz f P).mpr (l _ _ hx hz)

end IU1796.History
