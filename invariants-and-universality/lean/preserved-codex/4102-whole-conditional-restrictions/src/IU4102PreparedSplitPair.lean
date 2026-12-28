import IU4102PreparedSplitFibre

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {D₀ d t v c c' : M.obj}

theorem earlier (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (va : M.mem v s.P.a) (pre : Below (bookOf s h) d t v) : Earlier s h d t v := by
  have ord := IU4101.leOrd s.trees.height (.inl va)
  exact ⟨hd,ht,va,pre,fun i iv => rank_agreement s h act hd ht (s.trees.height.1 _ va _ iv)
    (fun j ji => pre j (ord.1 _ iv _ ji))⟩

theorem fibre_many (act : Actual s h D₀) (e : Earlier s h d t v) (k bound : N M) :
    (∃ l, bound ≤ l ∧ Siblings M.omega s.P.a s.L s.W v k.v l.v ∧ OnShared (bookOf s h) d t v l) ∧
    (Private (bookOf s h) d t v → ∃ l, bound ≤ l ∧ Siblings M.omega s.P.a s.L s.W v k.v l.v ∧
      ¬ OnShared (bookOf s h) d t v l) := by
  by_cases z : IU4102.void v
  · have eq := IU4103.emptyEq s.P.H z s.zero
    rw [eq]
    obtain ⟨l,bnd,ok⟩ := zero_common_many s h act e.left t bound
    refine ⟨⟨l,bnd,zero_siblings s _ _,ok⟩,?_⟩
    intro priv
    obtain ⟨m,bnd',no⟩ := zero_private_many s h act e.left priv bound
    exact ⟨m,bnd',zero_siblings s _ _,no⟩
  by_cases suc : ∃ u, IU4102.succ u v
  · obtain ⟨_,pr⟩ := suc
    exact ⟨successor_common_many s h e.here pr e.below k bound,
      fun priv => successor_private_many s h e.here pr e.below priv k bound⟩
  obtain ⟨eq,ar⟩ := rank_index_actual (P:=s.P) e.here
  have hr : Lim s (rankIndex s.P v) := ⟨ar,by rw [eq]; exact ⟨z,suc⟩⟩
  have free : IU4101FreeSlotAction.unaddressed s.P.a s.L v := by
    rintro ⟨_,_,_,ni⟩
    exact suc (tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ ni))
  have common := limit_common_many s h act e.left e.right hr (by rw [eq]; exact e.below) 0 bound
  rw [eq] at common
  obtain ⟨l,bnd,_,ok⟩ := common
  refine ⟨⟨l,bnd,free_siblings s free _ _,ok⟩,?_⟩
  intro priv
  have other := limit_private_many s h act e.left hr (t:=t) (by rwa [eq]) 0 bound
  rw [eq] at other
  obtain ⟨m,bnd',_,no⟩ := other
  exact ⟨m,bnd',free_siblings s free _ _,no⟩

theorem fibre_embedding (v k : M.obj) (P : N M → Prop)
    (defP : D (base M) (fun x => P (asN M x)))
    (many : ∀ bound : N M, ∃ l, bound ≤ l ∧ Siblings M.omega s.P.a s.L s.W v k l.v ∧ P l) :
    IU4102.emb (IU4102.el M.omega) (fun l => InFibre M.omega s.P.a s.L s.W v k l ∧ P (asN M l)) := by
  obtain ⟨U,hu⟩ := IU4103.sep s.P.H M.omega (Siblings M.omega s.P.a s.L s.W v k)
    (siblingsF 1 2 3 4 5 6 0) (IU4102.push M.omega (IU4102.push s.P.a
      (IU4102.push s.L (IU4102.push s.W (IU4102.push v (fun _ => k))))))
    (by intro; simp only [siblingsS,IU4102.push])
  have inf (n : N M) : ∃ l : N M, n ≤ l ∧ M.mem l.v U ∧ P l := by
    obtain ⟨l,b,sib,p⟩ := many n
    exact ⟨l,b,(hu l.v).mpr ⟨l.ok,sib⟩,p⟩
  obtain ⟨f,gf,fi,read⟩ := indices (fun n => M.mem n.v U ∧ P n)
    (((Num.norm (V.root M)).v.mem (V.const U)).and defP) inf
  refine ⟨f,⟨?_,gf.2⟩,fi⟩
  intro p hp
  obtain ⟨n,l,nw,lw,pr⟩ := gf.1 p hp
  let q : N M := ⟨l,lw⟩
  obtain ⟨lu,pq⟩ := (read q).mp ⟨n,p,hp,pr⟩
  exact ⟨n,l,nw,⟨(hu l).mp lu,(show asN M l = q from asN_v q).symm ▸ pq⟩,pr⟩

/-- The physical ranks need not yet have been renumbered to align parents. -/
structure Side (s : Setting M) (h : Batch M) (d t v : M.obj) : Prop where
  exactWord : ∀ k, Matched (bookOf s h) d t v k ↔ OnShared (bookOf s h) d t v k
  distinct : ∀ k l, item (bookOf s h) d v k = item (bookOf s h) d v l → k = l
  common : ∀ k, M.mem k M.omega → IU4102.emb (IU4102.el M.omega) (fun l =>
    InFibre M.omega s.P.a s.L s.W v k l ∧ Matched (bookOf s h) d t v (asN M l))
  limited : ¬ Private (bookOf s h) d t v → ∀ k, Matched (bookOf s h) d t v k
  other : Private (bookOf s h) d t v → ∀ k, M.mem k M.omega →
    IU4102.emb (IU4102.el M.omega) (fun l =>
      InFibre M.omega s.P.a s.L s.W v k l ∧ ¬ Matched (bookOf s h) d t v (asN M l))

theorem side (act : Actual s h D₀) (e : Earlier s h d t v) : Side s h d t v := by
  have on := fun k => matched_iff s h e.right e.here e.below k act
  have code := matched_code (bookOf s h) d t v (Num.norm (V.root M))
  refine ⟨on,fun _ _ => distinct s h act e.left e.here,?_,?_,?_⟩
  · intro k kw
    apply fibre_embedding s v k _ code
    intro bound
    obtain ⟨l,bnd,sib,ok⟩ := (fibre_many s h act e ⟨k,kw⟩ bound).1
    exact ⟨l,bnd,sib,(on l).mpr ok⟩
  · intro no k
    apply (on k).mpr
    apply (onShared_iff _).mpr
    intro j _
    exact Classical.byContradiction fun absent => no ⟨_,present _ _ _ _ _,absent⟩
  · intro yes k kw
    apply fibre_embedding s v k (fun l => ¬ Matched (bookOf s h) d t v l) code.neg
    intro bound
    obtain ⟨l,bnd,sib,fail⟩ := (fibre_many s h act e ⟨k,kw⟩ bound).2 yes
    exact ⟨l,bnd,sib,fun p => fail ((on l).mp p)⟩

structure Pairing (s : Setting M) (h : Batch M) (d t v c c' : M.obj) : Prop where
  prior : Earlier s h d t v
  left : Side s h d t v
  right : Side s h t d v
  first : IU4103.maps c M.omega M.omega
  single : IU4101.inj c
  second : IU4103.maps c' M.omega M.omega
  single' : IU4101.inj c'
  sharedView : ∀ k l : N M, SharedIndex c c' k.v l.v ↔ SameView (bookOf s h) d t v k l
  sharedItem : ∀ k l : N M, SharedIndex c c' k.v l.v ↔
    item (bookOf s h) d v k = item (bookOf s h) t v l

theorem pairing (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (va : M.mem v s.P.a) (pre : Below (bookOf s h) d t v) :
    ∃ c c', Pairing s h d t v c c' := by
  have e := earlier s h act hd ht va pre
  have many (n : N M) : ∃ j, n ≤ j ∧ Matched (bookOf s h) d t v j := by
    obtain ⟨j,bnd,_,hj⟩ := (fibre_many s h act e 0 n).1
    exact ⟨j,bnd,(matched_iff s h ht va pre j act).mpr hj⟩
  obtain ⟨a,b,ga,ia,gb,ib,eq⟩ := enumerate_matches s h act hd ht va many
  exact ⟨a,b,e,side s h act e,side s h act (swap_earlier s h e),ga,ia,gb,ib,eq,
    fun k l => (eq k l).trans (rank_agreement s h act hd ht va pre k l)⟩

theorem Pairing.parent (pair : Pairing s h d t v c c') {k l n : N M} {w : M.obj}
    (sh : SharedIndex c c' k.v l.v) (p : PhysicalParent M.omega s.P.a s.L s.W v k.v w n.v) :
    ∃ m : N M, PhysicalParent M.omega s.P.a s.L s.W v l.v w m.v ∧ SameView (bookOf s h) d t w n m := by
  obtain ⟨u,_,_,uv,uw⟩ := depth_of_parent s p
  obtain ⟨_,pr⟩ := tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ uv)
  have wv := ladderStrict s.trees.ladders uv uw (next _)
  obtain ⟨m,q,eq⟩ := ancestry_forward s h pair.prior pr ((pair.sharedView k l).mp sh) w wv n
    ((parent_real s pair.prior.here pr _ _ _).mpr p)
  exact ⟨m,(parent_real s pair.prior.here pr _ _ _).mp q,eq⟩

/-- Every input pair separated at the given cut admits the physical shared
slot relation and private witnesses at its actual least differing rank. -/
theorem least_pair (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    {b : M.obj} (ba : IU4102.le b s.P.a) (diff : ¬ IU4102.meet s.J b d t) :
    ∃ v c c', M.mem v b ∧ IU4102.meet s.J v d t ∧ ¬ IU4102.rel s.J v d t ∧
      Pairing s h d t v c c' ∧
      (Private (bookOf s h) d t v ∨ Private (bookOf s h) t d v) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have bad : ¬ Below (bookOf s h) d t b := fun p =>
    diff ((prefix_alphabet_iff diag s.tower s.trees hd ht ba).mpr p)
  have ob := IU4101.leOrd s.trees.height ba
  obtain ⟨v,vb,prev,ne⟩ := first_difference (bookOf s h) ob bad
  have va := IU4103.subOfLe s.trees.height ba v vb
  have mv := (prefix_alphabet_iff diag s.tower s.trees hd ht (.inl va)).mpr prev
  obtain ⟨c,c',pair⟩ := pairing s h act hd ht va prev
  refine ⟨v,c,c',vb,mv,?_,pair,private_of_ne _ ne⟩
  intro rel
  have step : IU4102.succ v (M.succ v) := by
    intro x
    change M.mem x (M.sUnion (M.pair v (M.pair v v))) ↔ M.mem x v ∨ x = v
    rw [M.union_spec]
    constructor
    · rintro ⟨a,ha,hx⟩
      rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
      · exact .inl hx
      exact .inr (((M.pair_spec _ _ _).mp hx).elim id id)
    rintro (hx|rfl)
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
    exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩
  have eq := prefix_alphabet_iff diag s.tower s.trees hd ht (IU4103.succLt s.P.H s.trees.height step va)
  exact ne (eq.mp (fun i iv => ((step i).mp iv).elim (mv i) (fun e => e.symm ▸ rel)) v
    (IU4103.succMem step))

#print axioms fibre_many
#print axioms side
#print axioms pairing
#print axioms Pairing.parent
#print axioms least_pair
end IU4102PreparedSplit
