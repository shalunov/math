import NativeLabels1634

/-! Internal valuation on transitive name hulls, for the very same filter.
The member witnesses for the graph and its range are quotient elements. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
namespace IU1634.Native
open IU16410 (Sets ZFCModel)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj} {o : V.obj}

abbrev carrier (c : Coded V P) (g : Generic P G) (o : V.obj) :=
  operations c g (inc g o V.omega) (inc g o V.omegaOne) (inc g o V.omegaTwo) (inc g o V.K)

theorem inc_pair (c : Coded V P) (g : Generic P G) (h : o ∈ G) (x y : V.obj) :
    inc g o (V.pair x y) = pair c g (inc g o x) (inc g o y) := by
  apply extensional c g
  intro z
  rw [inc_members g h]
  refine Iff.trans ?_ ((pair_spec c g _ _).choose_spec z).symm
  constructor
  · rintro ⟨u,m,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp m with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨x,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨y,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem inc_ordered (c : Coded V P) (g : Generic P G) (h : o ∈ G) (x y : V.obj) :
    inc g o (V.ordered x y) = (carrier c g o).ordered (inc g o x) (inc g o y) := by
  change inc g o (V.pair (V.pair x x) (V.pair x y)) = _
  rw [inc_pair c g h,inc_pair c g h,inc_pair c g h]
  rfl

theorem inc_entry (c : Coded V P) (g : Generic P G) (h : o ∈ G) (t x y : V.obj) :
    (carrier c g o).atPair (inc g o t) (inc g o x) (inc g o y) ↔ V.atPair t x y := by
  exact Iff.trans (iff_of_eq (congrArg (fun u => g.mem u (inc g o t))
    (inc_ordered c g h x y).symm)) (inc_mem c g h _ _)

theorem eval_graph (c : Coded V P) (g : Generic P G) (h : o ∈ G) (D : V.obj) :
    let E := carrier c g o
    ∃ F W : g.Domain, E.Map F (inc g o D) W ∧
      ∀ x, V.mem x D → E.app F (inc g o x) = g.name x := by
  let E := carrier c g o
  let law := fragment c g E.omega E.omegaOne E.omegaTwo E.K
  let R := fun x t => t = orderedName V o (canon V o x) x
  have d : Bin V R := by
    have Y := (DF.here (singleC V)).up
    have I := canonDF o Y
    have O := DF.const (bindC (bindC (singleC V))) o
    exact DP.eq (DF.here _) ((((I.ordered O).pair (I.ordered O)).ordered O).pair
      (((I.ordered O).pair (Y.ordered O)).ordered O))
  obtain ⟨S,s⟩ := IU16410.Construct.replace (A:=D) R d (fun _ _ => ⟨_,rfl,fun _ u => u⟩)
  obtain ⟨T,t⟩ := name_with c g S (R:=fun _ p => p = o) (by slots1634)
  obtain ⟨B,b⟩ := name_with c g D (R:=fun _ p => p = o) (by slots1634)
  have row {x : V.obj} (hx : V.mem x D) : E.atPair (g.name T) (inc g o x) (g.name x) :=
    (t _).mpr ⟨_,(s _).mpr ⟨x,hx,rfl⟩,ordered_eval c g h _ _ E.omega E.omegaOne E.omegaTwo E.K,
      o,h,rfl⟩
  have read {z} (hz : g.mem z (g.name T)) :
      ∃ u, V.mem u D ∧ z = E.ordered (inc g o u) (g.name u) := by
    obtain ⟨v,hv,rfl,_⟩ := (t _).mp hz
    obtain ⟨u,hu,r⟩ := (s _).mp hv
    unfold R at r
    subst v
    exact ⟨u,hu,ordered_eval c g h _ _ E.omega E.omegaOne E.omegaTwo E.K⟩
  have gr : Weak.Graph E (inc g o D) (g.name B) (g.name T) := by
    constructor
    · intro z hz
      obtain ⟨u,hu,eq⟩ := read hz
      exact ⟨inc g o u,g.name u,(inc_mem c g h _ _).mpr hu,
        (b _).mpr ⟨u,hu,rfl,o,h,rfl⟩,eq⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := (inc_members g h _ _).mp hu
      refine ⟨g.name x,row hx,?_⟩
      intro z hz
      obtain ⟨y,_,eq⟩ := read hz
      obtain ⟨i,j⟩ := law.toValOperations.ordered_injective eq
      exact j.trans (congrArg g.name (inc_injective c g h i).symm)
  exact ⟨g.name T,g.name B,gr.toMap law.toValOperations,
    fun _ hx => gr.app_eq law.toValOperations (row hx)⟩

def NamesFilter (P : Poset V) (o T : V.obj) :=
  ∀ {G : Set V.obj} (g : Generic P G), ∀ x, g.mem x (g.name T) ↔ ∃ p ∈ G, inc g o p = x

theorem literal_val (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    {T : V.obj} (e : NamesFilter P o T) (t : V.obj) :
    (carrier c g o).Val (g.name T) (inc g o t) (g.name t) := by
  obtain ⟨D,tr,m⟩ := ground_transitive_cover V t
  obtain ⟨F,W,map,eval⟩ := eval_graph c g h D
  refine ⟨inc g o D,F,W,?_,(inc_mem c g h _ _).mpr m,map,eval _ m,?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    obtain ⟨j,hj,rfl⟩ := (inc_members g h _ _).mp hy
    exact (inc_mem c g h _ _).mpr (tr _ hi _ hj)
  · intro x hx y
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    rw [eval _ hi]
    constructor
    · intro k
      obtain ⟨j,p,hp,r,rfl⟩ := (g.members _ _).mp k
      have hj := child tr hi (P:=P) (p:=p) ⟨p,self (g.valid p hp),r⟩
      exact ⟨inc g o j,inc g o p,(inc_mem c g h _ _).mpr hj,
        (e g _).mpr ⟨p,hp,rfl⟩,(inc_entry c g h _ _ _).mpr r,eval _ hj⟩
    · rintro ⟨u,v,hu,hv,r,j⟩
      obtain ⟨a,ha,rfl⟩ := (inc_members g h _ _).mp hu
      obtain ⟨p,hp,rfl⟩ := (e g _).mp hv
      exact (g.members _ _).mpr ⟨a,p,hp,(inc_entry c g h _ _ _).mp r,(eval _ ha).symm.trans j⟩

end IU1634.Native
