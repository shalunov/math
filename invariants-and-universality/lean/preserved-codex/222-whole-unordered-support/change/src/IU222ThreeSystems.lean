import IU222CommonBudget
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E r s : Real M} {f g : Fn M} {T : N M → Real M → N M}
    {n k a b d j i u o : N M}

def UniformMotion (k : N M) (f : Fn M) (G : M.obj) (n : N M) (E : Real M)
    (T : N M → Real M → N M) (o d : N M) (g : Fn M) (r : Real M)
    (l c u m : N M) :=
  ∀ b, m ≤ b → ∀ i, i < n → ∀ a, a < l → PreservesBlocks o d a →
    motionSum (Domain k f n E) (residual k) (observe k f (received G T)) (lifted k f G n)
      o d g a b u (install (f i) r) ≤ weighted c (square b)

theorem uniform_mono {l c C m v : N M}
    (q : UniformMotion k f G n E T o d g r l c u m) (y : c ≤ C) (h : m ≤ v) :
    UniformMotion k f G n E T o d g r l C u v :=
  fun b e i z a t f => ll (q b (ll h e) i z a t f) (wt_monoL _ y)

theorem uniform_bound (ad : AD M) (z : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T) (o : N M) (v : 0 < d) (e : Chart d g) :
    AE M (fun r => ∀ L, ∃ c, ∀ u, ∃ m, UniformMotion k f G n E T o d g r L c u m) := by
  apply (tagged_all ad z h l t o v e).imp
  intro r y L
  obtain ⟨c,w⟩ := bundle_budget h G n E t o e r y.2 (cp n L)
  refine ⟨c,fun u => ?_⟩
  obtain ⟨m,q⟩ := w u
  refine ⟨m,fun b s i p a j g₀ => ?_⟩
  have cpL : cp i a < cp n L := cp_lt (llt (monoL _ (.inr p)) (strictR _ j))
  have k₀ : Permit k f n E o d r (cp i a) := by
    obtain ⟨u,v⟩ := chart_install h (tll p l) r
    rw [Permit,lo_cp,hi_cp,Domain,u,v]
    exact ⟨p,g₀,p,y.1⟩
  have b₀ := q b s _ cpL k₀
  rwa [BundleCost,lo_cp,hi_cp] at b₀

def SharedScales (k : N M) (f : Fn M) (G : M.obj) (n : N M) (E : Real M)
    (T : N M → Real M → N M) (d : N M) (g p : Fn M) (r : Real M) :=
  ∀ L, ∃ c, ∀ u, ∃ m,
    UniformMotion k f G n E T 0 d g r L c u m ∧
    UniformMotion k f G n E T 0 (twice d) p r L c u m ∧
    UniformMotion k f G n E T d (twice d) p r L c u m

theorem three_systems (ad : AD M) (z : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T) (v : 0 < d) (e : Chart d g)
    {p : Fn M} (y : Chart (twice d) p) : AE M (SharedScales k f G n E T d g p) := by
  have w : 0 < twice d := tll v (leP d d)
  apply ((uniform_bound ad z h l t 0 v e).both
    ((uniform_bound ad z h l t 0 w y).both (uniform_bound ad z h l t d w y))).imp
  intro r a L
  obtain ⟨c,i⟩ := a.1 L
  obtain ⟨C,j⟩ := a.2.1 L
  obtain ⟨D,b⟩ := a.2.2 L
  refine ⟨plus c (plus C D),fun u => ?_⟩
  obtain ⟨m,H⟩ := i u
  obtain ⟨M₁,J⟩ := j u
  obtain ⟨M₂,K⟩ := b u
  exact ⟨plus m (plus M₁ M₂),uniform_mono H (leP _ _) (leP _ _),
    uniform_mono J (ll (leP _ _) (leQ _ _)) (ll (leP _ _) (leQ _ _)),
    uniform_mono K (ll (leQ _ _) (leQ _ _)) (ll (leQ _ _) (leQ _ _))⟩

end IU222FO.Decode
