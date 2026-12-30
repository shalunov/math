import RelayInclusionTablesNative
import RelayAttemptTreeNative
import StemLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V M : ZFCModel.{0}}

private theorem reflect_attempt_pair {X : V.obj} {a b : M.obj}
    (e : Inclusion V M) (eq : e.j X = M.ordered a b) :
    ∃ i j, e.j i = a ∧ e.j j = b ∧ X = V.ordered i j := by
  have one : V.mem X (V.singleton X) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have ab : M.atPair (e.j (V.singleton X)) a b := by
    change M.mem (M.ordered a b) (e.j (V.singleton X))
    rw [← eq]
    exact (e.mem _ _).mpr one
  obtain ⟨i,j,rfl,rfl,_⟩ := actual_inclusion_graph_entry e ab
  exact ⟨i,j,rfl,rfl,e.inj _ _ (eq.trans (e.ordered _ _).symm)⟩

private theorem reflect_attempt_graph {p n w : V.obj}
    (e : Inclusion V M) (graph : LevyGraph M (e.j p) (e.j n) (e.j w)) :
    LevyGraph V p n w := by
  constructor
  · intro t tp
    obtain ⟨a,b,an,bw,eq⟩ := graph.1 _ ((e.mem _ _).mpr tp)
    obtain ⟨i,ii,rfl⟩ := (e.members _ _).mp an
    obtain ⟨j,jj,rfl⟩ := (e.members _ _).mp bw
    exact ⟨i,j,ii,jj,e.inj _ _ (eq.trans (e.ordered _ _).symm)⟩
  · intro i ii
    obtain ⟨b,bw,ib,unique⟩ := graph.2 _ ((e.mem _ _).mpr ii)
    obtain ⟨j,jj,rfl⟩ := (e.members _ _).mp bw
    exact ⟨j,jj,(e.graph _ _ _).mp ib,fun _ ik =>
      e.inj _ _ (unique _ ((e.graph _ _ _).mpr ik))⟩

/-- The prefix domain is the range of the enumeration on n. This range
exists in V by separation inside the double union of its graph. -/
private theorem reflect_attempt_domain {f n : V.obj} {D : M.obj}
    (e : Inclusion V M) (dom : AttemptPrefixDomain M (e.j f) (e.j n) D) :
    ∃ B, e.j B = D ∧ AttemptPrefixDomain V f n B := by
  obtain ⟨B,r⟩ := V.cut (V.sUnion (V.sUnion f)) (push n (V.env f))
    (fun q => ∃ k, V.mem k (q 1) ∧ V.atPair (q 2) k (q 0)) (by sets16410)
  change ∀ x, V.mem x B ↔ V.mem x (V.sUnion (V.sUnion f)) ∧
    ∃ k, V.mem k n ∧ V.atPair f k x at r
  have old : AttemptPrefixDomain V f n B := by
    intro x
    refine (r x).trans ⟨And.right,?_⟩
    rintro ⟨k,kn,kx⟩
    have p : V.mem (V.pair k x) (V.sUnion f) :=
      (V.laws.union_spec _ _).mpr ⟨V.ordered k x,kx,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    exact ⟨(V.laws.union_spec _ _).mpr ⟨_,p,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,k,kn,kx⟩
  refine ⟨B,?_,old⟩
  apply M.laws.ext
  intro x
  constructor
  · intro xb
    obtain ⟨y,yb,rfl⟩ := (e.members _ _).mp xb
    obtain ⟨k,kn,ky⟩ := (old _).mp yb
    exact (dom _).mpr ⟨_,(e.mem _ _).mpr kn,(e.graph _ _ _).mpr ky⟩
  · intro xd
    obtain ⟨k,kn,kx⟩ := (dom _).mp xd
    obtain ⟨a,y,rfl,rfl,ay⟩ := actual_inclusion_graph_entry e kx
    exact (e.mem _ _).mpr ((old _).mpr ⟨a,(e.mem _ _).mp kn,ay⟩)

private theorem reflect_attempt_atomic {σ D Q : V.obj}
    (e : Inclusion V M) (test : AttemptAtomic M (e.j σ) (e.j D) (e.j Q)) :
    AttemptAtomic V σ D Q := by
  refine ⟨reflect_attempt_graph e test.1,?_⟩
  intro x y u v xu yv
  obtain ⟨same,edge⟩ := test.2 _ _ _ _ ((e.graph _ _ _).mpr xu) ((e.graph _ _ _).mpr yv)
  rw [e.mem,e.mem] at edge
  exact ⟨⟨fun h => e.inj _ _ (same.mp (congrArg e.j h)),
    fun h => e.inj _ _ (same.mpr (congrArg e.j h))⟩,edge⟩

/-- An included node satisfying the ambient attempt tests already satisfies
the original tests, including the actual prefix domains of its rows. -/
theorem actual_inclusion_attempt_node {w z O E J π Q X : V.obj}
    (e : Inclusion V M)
    (node : ActualAttemptNode M (e.j w) (e.j z) (e.j O) (e.j E) (e.j J) (e.j π) (e.j Q) (e.j X)) :
    ActualAttemptNode V w z O E J π Q X := by
  obtain ⟨n,p,g,a,xa,pg,nw,zn,graph,base,path,rows,uniq,shape,atom,root,square⟩ := node
  obtain ⟨n,a,rfl,rfl,enc⟩ := reflect_attempt_pair e xa
  obtain ⟨p,g,rfl,rfl,inner⟩ := reflect_attempt_pair e pg
  refine ⟨n,p,g,a,enc,inner,(e.mem _ _).mp nw,(e.mem _ _).mp zn,
    reflect_attempt_graph e graph,(e.graph _ _ _).mp base,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k l i j kl ki lj
    exact (e.graph _ _ _).mp (path _ _ _ _ ((e.mem _ _).mpr kl)
      ((e.graph _ _ _).mpr ki) ((e.graph _ _ _).mpr lj))
  · intro i
    constructor
    · rintro ⟨k,ki⟩
      obtain ⟨σ,h⟩ := (rows (e.j i)).mp ⟨_,(e.graph _ _ _).mpr ki⟩
      obtain ⟨j,τ,ji,_,jt⟩ := actual_inclusion_graph_entry e h
      exact ⟨τ,(e.inj _ _ ji) ▸ jt⟩
    · rintro ⟨σ,is⟩
      obtain ⟨k,h⟩ := (rows (e.j i)).mpr ⟨_,(e.graph _ _ _).mpr is⟩
      obtain ⟨l,j,_,ji,lj⟩ := actual_inclusion_graph_entry e h
      exact ⟨l,(e.inj _ _ ji) ▸ lj⟩
  · intro i σ τ is it
    exact e.inj _ _ (uniq _ _ _ ((e.graph _ _ _).mpr is) ((e.graph _ _ _).mpr it))
  · intro v vg
    obtain ⟨i,σ,eq⟩ := shape _ ((e.mem _ _).mpr vg)
    obtain ⟨j,τ,_,_,read⟩ := reflect_attempt_pair e eq
    exact ⟨j,τ,read⟩
  · intro i σ is
    obtain ⟨f,D,ef,dom,test⟩ := atom _ _ ((e.graph _ _ _).mpr is)
    obtain ⟨j,b,ji,rfl,eb⟩ := actual_inclusion_graph_entry e ef
    obtain ⟨B,rfl,old⟩ := reflect_attempt_domain e dom
    exact ⟨b,B,(e.inj _ _ ji) ▸ eb,old,reflect_attempt_atomic e test⟩
  · intro σ zs
    exact (transferSub e _ _).mp (root _ ((e.graph _ _ _).mpr zs))
  · intro i j σ τ f x y u v k is jt ij ke kf xy xu yv
    have eq : e.j k = M.ordered (e.j i) (e.j j) := (congrArg e.j ke).trans (e.ordered _ _)
    exact e.inj _ _ (square _ _ _ _ _ _ _ _ _ _
      ((e.graph _ _ _).mpr is) ((e.graph _ _ _).mpr jt) ((e.graph _ _ _).mpr ij)
      eq ((e.graph _ _ _).mpr kf) ((e.graph _ _ _).mpr xy) ((e.graph _ _ _).mpr xu)
      ((e.graph _ _ _).mpr yv))

/-- Strict extension and every row inclusion reflect to the original model. -/
theorem actual_inclusion_attempt_extends {X Y : V.obj}
    (e : Inclusion V M) (step : ActualAttemptExtends M (e.j X) (e.j Y)) :
    ActualAttemptExtends V X Y := by
  obtain ⟨n,p,g,n',p',g',a,a',xa,pg,ya,pg',lt,sub,rows⟩ := step
  obtain ⟨n,a,rfl,rfl,enc⟩ := reflect_attempt_pair e xa
  obtain ⟨p,g,rfl,rfl,inner⟩ := reflect_attempt_pair e pg
  obtain ⟨n',a',rfl,rfl,enc'⟩ := reflect_attempt_pair e ya
  obtain ⟨p',g',rfl,rfl,inner'⟩ := reflect_attempt_pair e pg'
  refine ⟨n,p,g,n',p',g',a,a',enc,inner,enc',inner',(e.mem _ _).mp lt,
    (transferSub e _ _).mp sub,?_⟩
  intro i σ τ is it
  exact (transferSub e _ _).mp (rows _ _ _ ((e.graph _ _ _).mpr is) ((e.graph _ _ _).mpr it))

end IU13B2.Dyadic.InternalTree.Loom
