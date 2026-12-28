import NativeChoice1634

/-! Realize the indexing relation itself by a ground name. This also
gives a uniform name for the generic subset of the original order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
namespace IU1634.Native
open IU16410 (Sets ZFCModel push ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj} {o : V.obj}

def twoName (V : ZFCModel.{0}) (o u v : V.obj) :=
  V.pair (V.ordered u o) (V.ordered v o)

def orderedName (V : ZFCModel.{0}) (o u v : V.obj) :=
  twoName V o (twoName V o u u) (twoName V o u v)

theorem two_eval (c : Coded V P) (g : Generic P G) (h : o ∈ G) (u v : V.obj) :
    g.name (twoName V o u v) = pair c g (g.name u) (g.name v) := by
  apply extensional c g
  intro x
  refine Iff.trans ?_ ((pair_spec c g _ _).choose_spec x).symm
  rw [g.members]
  constructor
  · rintro ⟨w,t,_,k,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp k with i|j
    · exact .inl (congrArg g.name (ordered_inj (M:=V) i).1)
    · exact .inr (congrArg g.name (ordered_inj (M:=V) j).1)
  · rintro (rfl|rfl)
    · exact ⟨_,o,h,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,o,h,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem ordered_eval (c : Coded V P) (g : Generic P G) (h : o ∈ G) (u v : V.obj)
    (w a b k : g.Domain) : g.name (orderedName V o u v) =
      (operations c g w a b k).ordered (g.name u) (g.name v) := by
  unfold orderedName
  rw [two_eval c g h,two_eval c g h,two_eval c g h]
  rfl

theorem index_name (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    {D K f : V.obj} (m : V.Map f D K) (w a b k : g.Domain) :
    ∃ T : g.Domain, ∀ x i : g.Domain, (operations c g w a b k).atPair T x i ↔
      ∃ u, V.mem u D ∧ g.name u = x ∧ inc g o (V.app f u) = i := by
  let F := fun u t => ∃ j, V.atPair f u j ∧ t = orderedName V o u (canon V o j)
  have d : Bin V F := by
    apply DP.some
    apply DP.both
    · slots1634
    apply DP.eq (DF.here _).up
    have U := (DF.here (singleC V)).up.up
    have J := canonDF o (DF.here (bindC (bindC (singleC V))))
    have O := DF.const (bindC (bindC (bindC (singleC V)))) o
    exact (((U.ordered O).pair (U.ordered O)).ordered O).pair
      (((U.ordered O).pair (J.ordered O)).ordered O)
  obtain ⟨S,s⟩ := IU16410.Construct.replace (A:=D) F d (by
    intro u hu
    refine ⟨_,⟨V.app f u,(m.2 _ hu).2,rfl⟩,?_⟩
    rintro _ ⟨j,q,rfl⟩
    rw [map_at m q])
  obtain ⟨T,t⟩ := name_with c g S (R:=fun _ p => p=o) (by slots1634)
  refine ⟨g.name T,fun x i => ?_⟩
  change g.mem ((operations c g w a b k).ordered x i) (g.name T) ↔ _
  refine (t ((operations c g w a b k).ordered x i)).trans ?_
  constructor
  · rintro ⟨v,hv,e,_⟩
    obtain ⟨u,hu,j,q,rfl⟩ := (s v).mp hv
    rw [ordered_eval c g h _ _ w a b k] at e
    obtain ⟨eq,eq'⟩ := (fragment c g w a b k).toValOperations.ordered_injective e
    exact ⟨u,hu,eq,(congrArg (inc g o) (map_at m q)).trans eq'⟩
  · rintro ⟨u,hu,rfl,rfl⟩
    exact ⟨_,(s _).mpr ⟨u,hu,_,(m.2 _ hu).2,rfl⟩,ordered_eval c g h _ _ w a b k,o,h,rfl⟩

theorem choice (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (w a b k : g.Domain) (x : g.Domain) :
    let E := operations c g w a b k
    ∃ i, E.Ordinal i ∧ E.Equinum x i := by
  obtain ⟨x,rfl⟩ := (readback g).2.1 x
  obtain ⟨D,tr,m⟩ := ground_transitive_cover V x
  obtain ⟨K,ord,f,fm,inj,_⟩ := V.laws.choice D
  obtain ⟨T,t⟩ := index_name c g h fm w a b k
  apply Labels.ord_labels (T:=T) (fragment c g w a b k) (inc_ordinal c g h w a b k ord)
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := child_names g tr m hy
    exact ⟨inc g o (V.app f u),(inc_mem c g h _ _).mpr (fm.2 u hu).1,(t _ _).mpr ⟨u,hu,rfl,rfl⟩⟩
  · intro u v i r s
    obtain ⟨x,hx,rfl,rfl⟩ := (t _ _).mp r
    obtain ⟨y,hy,rfl,e⟩ := (t _ _).mp s
    exact congrArg g.name (inj _ _ hx hy (inc_injective c g h e).symm)

theorem generic_name (c : Coded V P) (o : V.obj) :
    ∃ T, ∀ {G : Set V.obj} (g : Generic P G), ∀ x, g.mem x (g.name T) ↔
      ∃ p ∈ G, inc g o p = x := by
  obtain ⟨A,_,a,_⟩ := c
  let F := fun p t => t = V.ordered (canon V o p) p
  have d : Bin V F :=
    DP.eq (DF.here _) ((canonDF o (DF.here _).up).ordered (DF.here _).up)
  obtain ⟨T,t⟩ := IU16410.Construct.replace (A:=A) F d
    (fun p _ => ⟨_,rfl,fun _ e => e⟩)
  refine ⟨T,?_⟩
  intro G g x
  rw [g.members]
  constructor
  · rintro ⟨u,p,hp,m,rfl⟩
    obtain ⟨q,_,e⟩ := (t _).mp m
    obtain ⟨eq,rfl⟩ := ordered_inj (M:=V) e
    exact ⟨_,hp,congrArg g.name eq.symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,p,hp,(t _).mpr ⟨p,(a p).mpr (g.valid _ hp),rfl⟩,rfl⟩

end IU1634.Native
