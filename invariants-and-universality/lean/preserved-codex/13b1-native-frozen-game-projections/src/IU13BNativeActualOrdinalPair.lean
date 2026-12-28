import IU13BNativeActualBinaryClass
import IU13BNativeWideOrdinalProjection
import IU13BNativeSectionReadTreePrefix
import IU13BNativeTwoClosedBody

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree.Construction
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.StemCode
open IU13B2.Dyadic.InternalTree.Loom IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension

namespace IU13B1.NativeProjection

variable {M : ZFCModel.{0}}

def GameTreeProjects (M : ZFCModel.{0}) (π κ C l r : M.obj) :=
  ∃ z a x f, real M z ∧ real M a ∧ real M x ∧ Inputs M π l r z a ∧
    ReadRankBranch M κ C a x f

def OrdinalGameTree (M : ZFCModel.{0}) (F d κ C : M.obj) :=
  ∃ Y R T H, Baire M Y ∧ Rank.Height.closed M Y R ∧
    RankedTree M F d κ T ∧ SectionReadTree M F d Y R H ∧ CorrespondingProduct M T H C

theorem ordinalGameTree_of_two {π F d W κ : M.obj} {P : M.obj → M.obj → Prop}
    (grid : Grid M π) (h : Two M P) (w : words M F) (dm : M.Map d F M.omega)
    (di : M.InjOn d F) (onto : M.Onto d F M.omega) (wf : WF M F d W)
    (bound : M.sub M.omegaOne κ) :
    ∃ C, OrdinalGameTree M F d κ C ∧ ∀ l r, real M l → real M r →
      (P l r ↔ GameTreeProjects M π κ C l r) := by
  obtain ⟨Y,R,y,closed,body⟩ := two_closed_body grid h
  obtain ⟨T,H,C,tr,rd,j,proj⟩ := closed_ordinal_projection_wide w dm di onto wf y closed bound
  refine ⟨C,⟨Y,R,T,H,y,closed,tr,rd,j⟩,?_⟩
  intro l r lr rr
  rw [body l r lr rr]
  constructor
  · rintro ⟨z,a,zr,ar,pack,nb⟩
    obtain ⟨x,f,xr,b⟩ := (proj a ar).mp nb
    exact ⟨z,a,x,f,zr,ar,xr,pack,b⟩
  · rintro ⟨z,a,x,f,zr,ar,xr,pack,b⟩
    exact ⟨z,a,zr,ar,pack,(proj a ar).mpr ⟨x,f,xr,b⟩⟩

theorem ordinalGameTree_pair {A κ : M.obj}
    (v : Two M (M.atPair A)) (n : Two M (fun l r => ¬M.atPair A l r))
    (bound : M.sub M.omegaOne κ) :
    ∃ π F d C D, Grid M π ∧ OrdinalGameTree M F d κ C ∧ OrdinalGameTree M F d κ D ∧
      ∀ l r, real M l → real M r →
        (GameTreeProjects M π κ C l r ↔ M.atPair A l r) ∧
        (GameTreeProjects M π κ D l r ↔ ¬M.atPair A l r) := by
  obtain ⟨π,g⟩ := Cross.grid_exists M
  obtain ⟨F,w,d,dm,di,onto⟩ := number_words M
  obtain ⟨W,wf⟩ := tree_set M F d
  obtain ⟨C,ct,cr⟩ := ordinalGameTree_of_two g v w dm di onto wf bound
  obtain ⟨D,dt,dr⟩ := ordinalGameTree_of_two g n w dm di onto wf bound
  exact ⟨π,F,d,C,D,g,ct,dt,fun l r lr rr => ⟨(cr l r lr rr).symm,(dr l r lr rr).symm⟩⟩

/-- Each exact binary-coded game has its OWN complementary projected
pair in the actual final model. No assertion that the two distinct
binary game predicates are complements, nor that these trees are
complementing after forcing. -/
theorem actual_binary_ordinal_pairs {V : ZFCModel.{0}} {P L T D : V.obj} {φ ψ : Formula}
    {G : Set V.obj} (sys : System V P L T D φ ψ)
    (N : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {δ κ : (extension N g).obj} (b : IU13B1.Sparse.NativeBinaryObstruction sys N g δ κ)
    (bound : (extension N g).sub (extension N g).omegaOne κ) :
    let E := extension N g
    ∃ R S π F d C D π' F' d' C' D', Grid E π ∧ Grid E π' ∧
      OrdinalGameTree E F d κ C ∧ OrdinalGameTree E F d κ D ∧
      OrdinalGameTree E F' d' κ C' ∧ OrdinalGameTree E F' d' κ D' ∧
      (∀ l r, real E l → real E r →
        (GameTreeProjects E π κ C l r ↔ E.atPair R l r) ∧
        (GameTreeProjects E π κ D l r ↔ ¬E.atPair R l r) ∧
        (GameTreeProjects E π' κ C' l r ↔ E.atPair S l r) ∧
        (GameTreeProjects E π' κ D' l r ↔ ¬E.atPair S l r)) ∧
      (¬won E R ∨ ¬won E S) := by
  obtain ⟨R,S,rt,rn,st,sn,fail⟩ := IU13B1.Sparse.actual_binary_obstruction_classes sys N g b
  obtain ⟨π,F,d,C,D,g₀,c₀,d₀,f₀⟩ := ordinalGameTree_pair rt rn bound
  obtain ⟨π',F',d',C',D',g₁,c₁,d₁,f₁⟩ := ordinalGameTree_pair st sn bound
  refine ⟨R,S,π,F,d,C,D,π',F',d',C',D',g₀,g₁,c₀,d₀,c₁,d₁,?_,fail⟩
  intro l r lr rr
  exact ⟨(f₀ l r lr rr).1,(f₀ l r lr rr).2,(f₁ l r lr rr).1,(f₁ l r lr rr).2⟩

end IU13B1.NativeProjection
