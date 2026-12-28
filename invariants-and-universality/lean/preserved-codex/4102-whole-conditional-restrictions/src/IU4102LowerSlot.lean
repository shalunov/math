import IU4102SplitCandidate
import IU4102Ordinary

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable (s : Setting M) (h : Batch M) {m' : N M}

theorem AlignedLower (act : Actual s h D₀)
    (base : AlignedSplit s h d₀ d₁ k R T Y₀ Y₁ c₀ c₁)
    (ik : M.mem i k) (ma : IU4102.rel R i m.v a) (nb : IU4102.rel T i m'.v b)
    (eq : SameView (bookOf s h) d₀ d₁ i m m') : a = b := by
  obtain ⟨A,G,K,V,_,_,_,diag⟩ := s.diagram
  obtain ⟨J₀,dj⟩ := IU4103.total diag.family ((diag.raw Y₀).mpr base.left.target)
  obtain ⟨J₁,tj⟩ := IU4103.total diag.family ((diag.raw Y₁).mpr base.right.target)
  have rd : ReadDiagrams M.omega s.P.a s.L s.W s.T A G K V s.C s.E s.Q s.P.X s.B Y₀ Y₁ J₀ J₁ :=
    ⟨diag.toFixedBank,s.P.hw,s.trees.height,s.trees.ladders,s.tower,dj,tj⟩
  have simple : SimplePrefix s.E J₀ k := fun j jk =>
    moved_simple s h act base.prior.left base.left dj j (s.trees.height.1 _ base.prior.here _ jk)
  apply rd.rigid s.P.H base.prior.here base.below simple ik
  let x : N M := ⟨a,(base.left.per.types ma).2.2⟩
  let y : N M := ⟨b,(base.right.per.types nb).2.2⟩
  exact (node_value s (base.left.per.types ma).1 dj tj x y).mpr
    ((moved_value s base.left (k:=m) (l:=x) ma).symm.trans
      (((base.prior.old _ ik m m').mp eq).trans (moved_value s base.right (k:=m') (l:=y) nb)))

theorem rawLower (lo : RawBelow Y Z k) (ik : M.mem i k) (a b c : M.obj) :
    RawTest Y i a b c ↔ RawTest Z i a b c := by
  constructor
  · rintro ⟨f,g,h,t,e⟩
    exact ⟨_,_,(lo _ ik _).mp h,t,e⟩
  rintro ⟨f,g,h,t,e⟩
  exact ⟨_,_,(lo _ ik _).mpr h,t,e⟩

theorem fullShared (early : Earlier s h d₀ d₁ k) (ik : M.mem i k) :
    shared (bookOf s h) d₀ d₁ i = alphabet (bookOf s h) d₀ i := by
  apply M.ext
  intro z
  rw [shared_iff,early.below _ ik,and_self]

theorem lowerUpper (act : Actual s h D₀) (F : Layout s)
    (base : F.Based h d₀ d₁ R T Y₀ Y₁) (ty : F.Typed Y Z)
    (sh : Shape s w) (sv : Shape s v) (hw : Holds s R w) (hv : Holds s T v)
    (rk : M.mem (rank s.P.I r) F.k) (ri : IU4102.succ (rank s.P.I r) i) :
    UpperDemand s d₀ d₁ (rank s.P.I r) i (shared (bookOf s h) d₀ d₁ (rank s.P.I r))
      w v Y Z l l := by
  have e := base.split.prior
  rw [fullShared s h e rk]
  have ik := IU4103.succLt s.P.H (IU4103.ordMember s.trees.height F.ka) ri rk
  have ia := ik.elim (fun lt => s.trees.height.1 _ F.ka _ lt) (fun eq => eq.symm ▸ F.ka)
  have low : Below (bookOf s h) d₀ d₁ i := fun j ji =>
    e.below j (ik.elim (fun t => (IU4103.ordMember s.trees.height F.ka).1 _ t _ ji)
      (fun eq => eq ▸ ji))
  have ei := earlier s h act e.left e.right ia low
  have unique {x : M.obj} {u : N M} (hx : M.mem x s.P.X) (su : Shape s u) (D : M.obj) :
      Compatible s (alphabet (bookOf s h) x (rank s.P.I r)) x x (rank s.P.I r) i u u D D l l := by
    intro a b c d ab cd ea ec eq
    have ar := su.2.2 _ _ ab
    have cr := su.2.2 _ _ cd
    have same : lo a = lo c := by rw [← rank_index_read ar,ea,← ec,rank_index_read cr]
    have num := (whole_unique s h act hx ia ri).mp eq
    have ac : a = c := (IU4101DenseMixed.pair_split a).symm.trans (by
      rw [same,num,IU4101DenseMixed.pair_split])
    rw [(su.1.1 _ _ _ _ ab cd).mp ac]
  refine ⟨unique e.left sh Y,?_,?_⟩
  · rw [e.below _ rk]
    exact unique e.right sv Z
  intro a b c d ab cd ea ec eq
  have view := (whole_restricted s h act ei ri).mp eq
  have x := splitHold sh hw ab ea
  have y := splitHold sv hv cd ec
  rcases ik with t|rfl
  · have sd := AlignedLower s h act base.split t x y view
    rw [sd]
    exact rawLower ty.1 t _ _ _
  have hit := (base.split.exactView _ _ _ _ x y).mpr view
  constructor
  · rintro ⟨f,g,hg,hg',u⟩
    obtain ⟨p,hp,hp'⟩ := (ty.2.1 _ _ hit g).mp ⟨_,hg,hg'⟩
    exact ⟨_,_,hp,hp',u⟩
  rintro ⟨f,g,hg,hg',u⟩
  obtain ⟨p,hp,hp'⟩ := (ty.2.1 _ _ hit g).mpr ⟨_,hg,hg'⟩
  exact ⟨_,_,hp,hp',u⟩

end IU4102Physical
