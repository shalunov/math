import IU4102RestrictedAligned

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r : N M} {U U' Y Z b y w : M.obj}

/-- Exact incidence on the moved slots. The records, test words and
restrictions in the comparison all use the original prepared coordinates. -/
structure AlignedClasses (s : Setting M) (h : Batch M) (d t k i U U' p p' q q' : M.obj) : Prop where
  left : ClassLabels M.omega s.P.a s.L s.W i p (Private (bookOf s h) d t k)
  right : ClassLabels M.omega s.P.a s.L s.W i p' (Private (bookOf s h) t d k)
  sharedLeft : SharedLabels M.omega s.P.a s.L s.W i q (LocalOnly s h d t k i)
  sharedRight : SharedLabels M.omega s.P.a s.L s.W i q' (LocalOnly s h t d k i)
  exactLeft : ∀ (m n : N M) (b y : M.obj), IU4102.rel U i m.v b → IU4102.rel U i n.v y →
    (InGroup p b y ↔ Restricted s (shared (bookOf s h) d t k) d d k i m n)
  exactRight : ∀ (m n : N M) (b y : M.obj), IU4102.rel U' i m.v b → IU4102.rel U' i n.v y →
    (InGroup p' b y ↔ Restricted s (shared (bookOf s h) t d k) t t k i m n)
  exactCross : ∀ (m n : N M) (b y : M.obj), IU4102.rel U i m.v b → IU4102.rel U' i n.v y →
    (MemberPair p p' q q' b y ↔ Restricted s (shared (bookOf s h) d t k) d t k i m n)

theorem AlignedClasses.reversed (g : AlignedClasses s h d t k i U U' p p' q q') :
    AlignedClasses s h t d k i U' U p' p q' q := by
  refine ⟨g.right,g.left,g.sharedRight,g.sharedLeft,g.exactRight,g.exactLeft,?_⟩
  intro n m y b ny mb
  rw [shared_flip _ t d]
  constructor
  · rintro ⟨u,v,yu,bv,a,au,av⟩
    exact restricted_symm s ((g.exactCross _ _ _ _ mb ny).mp ⟨v,u,bv,yu,a,av,au⟩)
  intro eq
  obtain ⟨v,u,bv,yu,a,av,au⟩ := (g.exactCross _ _ _ _ mb ny).mpr (restricted_symm s eq)
  exact ⟨u,v,yu,bv,a,au,av⟩

theorem AlignedSplit.restrictedLabels (act : Actual s h D₀) (ad : IU4102.AD M.omega)
    (a : AlignedSplit s h d t k U U' Y Z c c') (pr : IU4102.succ k i) :
    ∃ p p' q q', AlignedClasses s h d t k i U U' p p' q q' := by
  by_cases ia : M.mem i s.P.a
  · have data := restricted_pair s h act a.prior ia pr
    obtain ⟨p,p',q,q',lp,lp',lq,lq',grp,grp',both⟩ := data.labels ia a.left.per a.right.per
      (fun m n _ _ mb ny => a.restrictedSiblings s h act ia pr (m:=m) (n:=n) mb ny)
    refine ⟨p,p',q,q',lp,lp',lq,lq',grp,?_,both⟩
    rw [shared_flip _ t d]
    exact grp'
  obtain ⟨p,q,lp,lq⟩ := inactive_labels s ad i (Private (bookOf s h) d t k) (LocalOnly s h d t k i)
  obtain ⟨p',q',lp',lq'⟩ := inactive_labels s ad i (Private (bookOf s h) t d k) (LocalOnly s h t d k i)
  exact ⟨p,p',q,q',lp,lp',lq,lq',
    fun _ _ _ _ mb _ => (ia (a.left.per.types mb).1).elim,
    fun _ _ _ _ mb _ => (ia (a.right.per.types mb).1).elim,
    fun _ _ _ _ mb _ => (ia (a.left.per.types mb).1).elim⟩

theorem AlignedClasses.common_iff (a : AlignedSplit s h d t k U U' Y Z c c')
    (g : AlignedClasses s h d t k i U U' p p' q q') (mb : IU4102.rel U i m.v b) :
    MemberPair p p q q b b ↔ ∃ n, Restricted s (shared (bookOf s h) d t k) d t k i m n := by
  have ia := (a.left.per.types mb).1
  constructor
  · rintro ⟨v,_,bv,_,u,uv,_⟩
    obtain ⟨j,uj⟩ := IU4103.total g.sharedRight.labels (IU4103.typed g.sharedLeft.labels uv).1
    obtain ⟨y,yj⟩ := g.right.covers _ (IU4103.typed g.sharedRight.labels uj).2
    obtain ⟨n,ny⟩ := a.right.per.ontoAt ia (IU4103.typed g.right.labels yj).1
    let r : N M := ⟨n,(a.right.per.types ny).2.1⟩
    exact ⟨r,(g.exactCross m r b y mb ny).mp ⟨v,j,bv,yj,u,uv,uj⟩⟩
  rintro ⟨n,hit⟩
  obtain ⟨y,ny⟩ := a.right.per.defined ia n.ok
  obtain ⟨v,_,bv,_,u,uv,_⟩ := (g.exactCross m n b y mb ny).mpr hit
  exact ⟨v,v,bv,bv,u,uv,uv⟩

theorem AlignedClasses.classBits (act : Actual s h D₀)
    (a : AlignedSplit s h d t k U U' Y Z c c') (pr : IU4102.succ k i)
    (g : AlignedClasses s h d t k i U U' p p' q q') : ClassBits Y i c p := by
  rintro b y x ⟨v,bv,yv⟩ ⟨f,fx,_⟩
  by_cases ia : M.mem i s.P.a
  · obtain ⟨j,fj⟩ := IU4103.total a.second.labels (IU4103.typed a.first.labels fx).1
    obtain ⟨m,mb⟩ := a.left.per.ontoAt ia (IU4103.typed g.left.labels bv).1
    obtain ⟨n,ny⟩ := a.left.per.ontoAt ia (IU4103.typed g.left.labels yv).1
    obtain ⟨l,lx⟩ := a.left.per.ontoAt a.prior.here (IU4103.typed a.first.labels fx).2
    obtain ⟨r,rj⟩ := a.right.per.ontoAt a.prior.here (IU4103.typed a.second.labels fj).2
    let u : N M := ⟨l,(a.left.per.types lx).2.1⟩
    let z : N M := ⟨r,(a.right.per.types rj).2.1⟩
    let M₀ : N M := ⟨m,(a.left.per.types mb).2.1⟩
    let M₁ : N M := ⟨n,(a.left.per.types ny).2.1⟩
    have same := (a.exactView u z x j lx rj).mp ⟨f,fx,fj⟩
    have eq := (g.exactLeft M₀ M₁ _ _ mb ny).mp ⟨v,bv,yv⟩
    rw [← a.left.link s.P.H pr mb lx,← a.left.link s.P.H pr ny lx]
    exact restricted_link s h act ia pr eq (l:=u) (r:=u) (same_onShared _ same)
      ⟨rfl,rfl,fun _ _ => rfl⟩
  exact iff_of_false (noBits a.left.target ia _ _) (noBits a.left.target ia _ _)

theorem AlignedClasses.crossBits (act : Actual s h D₀)
    (a : AlignedSplit s h d t k U U' Y Z c c') (pr : IU4102.succ k i)
    (g : AlignedClasses s h d t k i U U' p p' q q') : CrossBits Y Z i c c' p p' q q' := by
  rintro b y x j ⟨v,w,bv,yw,match'⟩ ⟨f,fx,fj⟩
  by_cases ia : M.mem i s.P.a
  · obtain ⟨m,mb⟩ := a.left.per.ontoAt ia (IU4103.typed g.left.labels bv).1
    obtain ⟨n,ny⟩ := a.right.per.ontoAt ia (IU4103.typed g.right.labels yw).1
    obtain ⟨l,lx⟩ := a.left.per.ontoAt a.prior.here (IU4103.typed a.first.labels fx).2
    obtain ⟨r,rj⟩ := a.right.per.ontoAt a.prior.here (IU4103.typed a.second.labels fj).2
    let u : N M := ⟨l,(a.left.per.types lx).2.1⟩
    let z : N M := ⟨r,(a.right.per.types rj).2.1⟩
    let M₀ : N M := ⟨m,(a.left.per.types mb).2.1⟩
    let M₁ : N M := ⟨n,(a.right.per.types ny).2.1⟩
    have same := (a.exactView u z x j lx rj).mp ⟨f,fx,fj⟩
    have eq := (g.exactCross M₀ M₁ _ _ mb ny).mp ⟨v,w,bv,yw,match'⟩
    rw [← a.left.link s.P.H pr mb lx,← a.right.link s.P.H pr ny rj]
    exact restricted_link s h act ia pr eq (same_onShared _ same) same
  exact iff_of_false (noBits a.left.target ia _ _) (noBits a.right.target ia _ _)

#print axioms AlignedClasses.reversed
#print axioms AlignedSplit.restrictedLabels
#print axioms AlignedClasses.common_iff
#print axioms AlignedClasses.classBits
#print axioms AlignedClasses.crossBits
end IU4102PreparedSplit
