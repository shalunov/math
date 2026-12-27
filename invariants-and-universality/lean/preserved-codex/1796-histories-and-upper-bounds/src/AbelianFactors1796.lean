import PositiveMetric1796
import InternalTopology16411

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {s t d U : M.obj}

/-- The internal topology in the abelian arm need not be first countable. -/
structure HausdorffGroup (s : M.obj) : Prop extends GroupTopology G s where
  separated : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → x ≠ y →
    ∃ U V, M.mem U s ∧ M.mem V s ∧ M.mem x U ∧ M.mem y V ∧
      ∀ z, M.mem z U → ¬M.mem z V

theorem HausdorffGroup.sin (hs : HausdorffGroup G s) (ab : Abelian G) :
    HausdorffSIN G s := by
  refine ⟨hs.toGroupTopology,hs.separated,fun V hv e =>
    ⟨V,hv,e,fun _ h => h,?_⟩⟩
  intro g x hg hx
  have u := hs.subsets _ hv _ hx
  have eq : G.prod g (G.inverse g) = G.id := (G.inv_law _ hg).2
  have unit : G.prod x G.id = x := (G.unit_law _ u).2
  rw [ab _ _ hg u,assoc G u hg (inverse_mem G hg),eq,unit]
  exact hx

theorem metric_sin (g : LeftGauge G t d) (ab : Abelian G) : MetrizableSIN G t := by
  have a := metrizable_gauge G g
  have top : HausdorffGroup G t := ⟨g.top,a.hausdorff⟩
  refine ⟨g.top,a.hausdorff,?_,(top.sin G ab).sin⟩
  intro x hx
  obtain ⟨Q,q,k⟩ := fractions M
  obtain ⟨f,m,o⟩ := enumerate (q.has (twoRadius M)) k
  obtain ⟨R,l⟩ := M.relate G.carrier M.omega (push f (push d (M.env x)))
    (fun b => ∃ u, M.atPair (b 2) (b 1) u ∧ Test M (b 3) (b 4) (b 0) u)
    (by unfold Test; sets16410)
  change M.Rel G.carrier M.omega R (fun y i => ∃ u, M.atPair f i u ∧ Test M d x y u) at l
  refine ⟨R,fun V hv h => ?_⟩
  obtain ⟨r,k'⟩ := g.basis _ hx _ hv h
  obtain ⟨i,hi,e⟩ := o _ (q.has r)
  obtain ⟨B,hb,b⟩ := g.balls _ hx r
  refine ⟨i,B,hi,hb,(b _).mpr ⟨hx,g.diag _ hx r⟩,fun y hy =>
    k' _ ((b _).mp hy).1 ((b _).mp hy).2,fun y => (b _).trans ?_⟩
  constructor
  · rintro ⟨hy,cut⟩
    exact (l.2 _ _ hy hi).mpr ⟨_,(m.2 _ hi).2,by rw [e]; exact test_iff.mpr cut⟩
  · intro h'
    obtain ⟨hy,_,u,p,t'⟩ := (domain_rel l _ _).mp h'
    rw [← map_at m p,e] at t'
    exact ⟨hy,test_iff.mp t'⟩

/-- Retain onto from Scale.quotient before passing to the weaker Factors API. -/
theorem abelian_factor (hs : HausdorffSIN G s) (ab : Abelian G)
    (w : WeightLE G s M.K) (hu : M.mem U s) (e : M.mem G.id U) :
    ∃ H : GroupCode M, ∃ t q V, Ground.Metrizable H t ∧ WeightLE H t M.K ∧ Abelian H ∧
      Hom G H q ∧ M.Onto q G.carrier H.carrier ∧ ContinuousOn M G.carrier s t q ∧
      M.mem V t ∧ M.mem H.id V ∧ ∀ y, M.mem y G.carrier → M.mem (M.app q y) V → M.mem y U := by
  obtain ⟨A,f,p⟩ := Top.steps hs
  obtain ⟨a,v,k,sub,h⟩ := hs.sin _ hu e
  have l := (p.members _).mpr ⟨v,k,(Top.stable (G := G) (hs.subsets _ v)).mpr h⟩
  obtain ⟨u,g,b⟩ := M.iterate p.graph l
  have sc := p.scale g b
  obtain ⟨_,_,_,_,q,_,raw⟩ := sc.quotient
  obtain ⟨t,top⟩ := Top.uniform raw sc
  obtain ⟨V,v',h',c⟩ := top.refine
  have j := top.metric
  refine ⟨raw.group,t,q,V,⟨j.toGroupTopology,j.hausdorff,j.firstCountable _ raw.group.unit_mem⟩,
    top.weight w,?_,raw.hom,raw.onto,top.cont,v',h',?_⟩
  · intro x y hx hy
    obtain ⟨i,hi,rfl⟩ := raw.onto _ hx
    obtain ⟨m,hm,rfl⟩ := raw.onto _ hy
    rw [← raw.hom.2.2 _ _ hi hm,← raw.hom.2.2 _ _ hm hi,ab _ _ hi hm]
  · intro y hy z
    have hit := c y hy z
    rw [map_at g b.1] at hit
    exact sub _ hit

end IU1796.History
