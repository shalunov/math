module
public import StrictGenericFace15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone.Atlas15
variable {n : ℕ}

/-- A family of compact strata in all dimensions. The records below
contain manifold charts, local representatives, their gauge and the
actual order columns; they do not mention nonvanishing determinants. -/
structure StrataData (n:ℕ) where
  S : ℕ→Type
  X : {d:ℕ}→S d→Type
  [top : ∀ {d} (s:S d),TopologicalSpace (X s)]
  [haus : ∀ {d} (s:S d),T2Space (X s)]
  [compact : ∀ {d} (s:S d),CompactSpace (X s)]
  e : ∀ {d} (s:S d), X s → OpenPartialHomeomorph (X s) (Vec d)
  src : ∀ {d} (s:S d) (p:X s), p∈(e s p).source
  centered : ∀ {d} (s:S d) (p:X s), e s p p=0
  R : ∀ {d} (s:S d), Set (X s)
  denseTorus : ∀ {d} (s:S d) (p:X s), ∀ᶠ y in 𝓝 (0:Vec d), Torus y→(e s p).symm y∈R s
  gaugeDim : ∀ {d},S d→ℕ
  A : ∀ {d} (s:S d),Rows n (gaugeDim s)
  C : ∀ {d} (s:S d),X s→Rows n d
  u : ∀ {d} (s:S d),X s→Fin n→Vec d→ℂ
  analytic : ∀ {d} (s:S d) p i, AnalyticAt ℂ (u s p i) 0
  unit : ∀ {d} (s:S d) p i,u s p i 0≠0
  change : ∀ {d} (s:S (d+1)) i j x,x∈(e s j).target→(e s j).symm x∈(e s i).source→
    ContDiffAt ℝ 1 ((e s i) ∘ (e s j).symm) x
  regular : ∀ {d} (s:S (d+1)) (P:Matrix (Fin (d+1)) (Fin n) ℂ), P*castOrders (A s)=0→
    RegularCharts (e s) (R s) P (fun m=>chartMonomial (C s m) (u s m))

attribute [instance] StrataData.top StrataData.haus StrataData.compact

/-- Purely local compatibility of a compact divisor with its parent.
At every point of the child, its exponents literally drop the normal
column. At the chosen base point the coordinate functions are the actual
restricted units, as germs. No mass, positive residue or rank hypothesis. -/
structure DivisorAbove (B:StrataData n) {d} (s:B.S (d+1)) (a:B.X s) (j:Fin (d+1)) where
  child : B.S d
  base : B.X child
  liftPoint : B.X child → B.X s
  base_lift : liftPoint base=a
  normal : B.X child→Fin (d+1)
  base_normal : normal base=j
  orders : ∀p i,B.C s (liftPoint p) i (normal p)=B.C s a i j
  face : ∀p,B.C child p = faceOrders (B.C s (liftPoint p)) (normal p)
  trace : ∀i, B.u child base i =ᶠ[𝓝 0] faceUnits (B.u s a) j i
  gauge : ∀ (Q:Matrix (Fin d) (Fin n) ℂ),
    Q*castOrders (appendOrders (fun i=>B.C s a i j) (B.A s))=0→ Q*castOrders (B.A child)=0

theorem coefficients_of_germs {d r} {P:Matrix (Fin r) (Fin n) ℂ} {C:Rows n d}
    {u v:Fin n→Vec d→ℂ} (eq:∀i,u i=ᶠ[𝓝 0]v i) (l:Fin r→Vec d) :
    ∀ᶠ x in 𝓝 (0:Vec d), invariantForm P (chartMonomial C u) x l = invariantForm P (chartMonomial C v) x l := by
  have eg (i) : chartMonomial C u i=ᶠ[𝓝 0] chartMonomial C v i := (eq i).mul (EventuallyEq.rfl)
  filter_upwards [eventually_all.mpr (fun i=>(eg i).eventuallyEq_nhds)] with x hx
  simp only [invariantForm_apply,fun i=>(hx i).fderiv_eq (𝕜:=ℂ),fun i=>(hx i).eq_of_nhds]

/-- On a genuine hereditary compact crossings atlas, nonzero volume at
one regular point gives a chart with FULL order determinant, not merely
a character direction or a nonzero residue on a possibly different object. -/
theorem compact_strata_corner (B:StrataData n)
    (divisors:∀{d} (s:B.S (d+1)) (a:B.X s) (j:Fin (d+1)), (fun i=>B.C s a i j)≠0→
      Nonempty (DivisorAbove B s a j)) :
    ∀{d} (s:B.S d) (P:Matrix (Fin d) (Fin n) ℂ),P*castOrders (B.A s)=0→
    ∀(m a:B.X s),m∈B.R s→m∈(B.e s a).source→
    (∀ᶠ x in 𝓝 (B.e s a m),invariantForm P (chartMonomial (B.C s a) (B.u s a)) x (axis (d:=d)) ≠ 0) →
    ∃b:B.X s,(P*castOrders (B.C s b)).det≠0 := by
  intro d
  induction d with
  | zero =>
    intro s P _ m _ _ _ _
    exact ⟨m,by simp⟩
  | succ d IH =>
    intro s P kill m a mr ma vol
    obtain ⟨b,j,fr⟩:=compact_nonzero_residue (B.e s) (B.src s) (B.centered s) (B.change s)
      (B.R s) P (B.C s) (B.u s) (B.regular s P kill) (B.analytic s) (B.unit s) m a mr ma vol
    obtain ⟨Q,c,cn,hq,equiv,lower⟩:=order_and_face_nonzero P (B.A s) kill _ j _ (B.analytic s b) (B.unit s b) fr
    have active : (fun i=>B.C s b i j)≠0 := by
      obtain ⟨z,zj,_,nv⟩:=fr.exists
      have nz:=normed_nonzero_column P (B.C s b) (B.u s b) z j zj nv
      intro z;apply nz
      have h (i) := congrFun z i
      simp [show (fun i=>((B.C s b i j:ℤ):ℂ))=0 by ext i;simp [show B.C s b i j=0 from h i]]
    obtain ⟨D⟩:=divisors s b j active
    have orderBase : B.C D.child D.base = faceOrders (B.C s b) j := by simpa [D.base_lift,D.base_normal] using D.face D.base
    let e:=B.e D.child D.base
    have target : (0:Vec d) ∈e.target := by simpa [e,B.centered] using (e.map_source (B.src D.child D.base))
    have same := coefficients_of_germs (P:=Q) (C:=faceOrders (B.C s b) j) (D.trace) axis
    have mt : ∀ᶠ y in 𝓝 (0:Vec d), y∈e.target := e.open_target.mem_nhds target
    obtain ⟨y,⟨ty,pos⟩,hy,reg,near⟩:=(lower.and_eventually (mt.and
      ((B.denseTorus D.child D.base).and same.eventually_nhds))).exists
    have v : ∀ᶠ x in 𝓝 (e (e.symm y)), invariantForm Q
        (chartMonomial (B.C D.child D.base) (B.u D.child D.base)) x axis ≠0 := by
      rw [e.right_inv hy,orderBase]
      filter_upwards [near,pos] with x hx px; rwa [hx]
    obtain ⟨z,hz⟩:=IH D.child Q (D.gauge Q hq) (e.symm y) D.base (reg ty) (e.map_target hy) v
    refine ⟨D.liftPoint z,(equiv (B.C s (D.liftPoint z)) (D.normal z) (D.orders z)).2 ?_⟩
    rwa [←D.face z]

end EAC.ResultI.StrictCone.Atlas15
end
