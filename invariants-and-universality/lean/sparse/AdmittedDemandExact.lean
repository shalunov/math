module
public import MixedReceiverExact

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver
open IU.ValencyUpper MenuNormalization OpenMenu PacketGraft MenuGraft
noncomputable section

/-- A variable-scale demand already cut into actual packets. The source
history is not an arbitrary product: a nonroot piece requires a specific
owned parent exit, and its scale is exactly that exit's recorded weight. -/
structure Demand (P : Palette.{u}) (κ m : Cardinal.{u}) where
  Index : Type u
  scale : Index → DegreeCode κ
  pkt : ∀ i, Packet P κ m (scale i).value
  up : Index → Option (Σ i : Index, (pkt i).points)
  rank : Index → ℕ
  proper : ∀ {i j x}, up i = some ⟨j,x⟩ → rank j < rank i
  tie : ∀ {i j x}, up i = some ⟨j,x⟩ → (pkt j).exit x = some (scale i)
  startBridge : ∀ i, up i = none → Cardinal.mk ((pkt i).sys.members (pkt i).first) = 2

namespace Demand
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (D : Demand P κ m)

abbrev X (i : D.Index) := ((D.pkt i).points : Type u)
abbrev B (i : D.Index) := ((D.pkt i).tags : Type u)
abbrev Point := Σ i : D.Index, D.X i

abbrev Starts (d : DegreeCode κ) := {i : D.Index // D.up i = none ∧ D.scale i = d}
abbrev Children (x : D.Point) := {i : D.Index // D.up i = some x}

def port (i : D.Index) : Option (D.X i) :=
  (D.up i).elim none (fun _ => some (D.pkt i).parent)

theorem parent_clear {i j : D.Index} {x : D.X j} (h : D.up i = some ⟨j,x⟩) :
    x ≠ (D.pkt j).parent := by
  intro he
  have h' := D.tie h
  rw [he,(D.pkt j).parentLabel] at h'
  cases h'

theorem parent_owned {i j : D.Index} {x : D.X j} (h : D.up i = some ⟨j,x⟩) :
    some x ≠ D.port j := by
  unfold port
  cases D.up j with
  | none => simp
  | some y => exact fun he => D.parent_clear h (Option.some.inj he)

def Own (i : D.Index) : Type u := {x : D.X i // some x ≠ D.port i}
abbrev OwnPoint := Σ i : D.Index, D.Own i

theorem up_none_of_not_isSome {i : D.Index} (hS : ¬(D.up i).isSome = true) :
    D.up i = none := by
  cases h : D.up i with
  | none => rfl
  | some x => exact (hS (by simp [h])).elim

def graftUp (i : D.Index) : Option D.OwnPoint :=
  if h : (D.up i).isSome = true then
    let u := (D.up i).get h
    have hu : D.up i = some u := (Option.some_get h).symm
    some ⟨u.1,⟨u.2,D.parent_owned hu⟩⟩
  else none

theorem get_up_some {i : D.Index} {x : D.Point} (h : D.up i = some x)
    (hS : (D.up i).isSome = true) : (D.up i).get hS = x :=
  Option.some.inj ((Option.some_get hS).trans h)

theorem up_graph_of_none {i : D.Index} (h : D.up i = none) : D.graftUp i = none := by
  unfold graftUp
  have hS : (D.up i).isSome ≠ true := by simp [h]
  exact dite_eq_right hS

theorem up_graph_of_some {i j : D.Index} {x : D.X j} (h : D.up i = some ⟨j,x⟩) :
    D.graftUp i = some ⟨j,⟨x,D.parent_owned h⟩⟩ := by
  unfold graftUp
  have hS : (D.up i).isSome = true := by simp [h]
  rw [dite_eq_left hS]
  let u := (D.up i).get hS
  let hu : D.up i = some u := (Option.some_get hS).symm
  change some (⟨u.1,⟨u.2,D.parent_owned hu⟩⟩ : D.OwnPoint) = some _
  have he : u = (⟨j,x⟩ : D.Point) := D.get_up_some h hS
  have hv : (⟨u,hu⟩ : {z : D.Point // D.up i = some z}) = ⟨⟨j,x⟩,h⟩ := Subtype.ext he
  exact congrArg (fun z : {z : D.Point // D.up i = some z} =>
    some (⟨z.val.1,⟨z.val.2,D.parent_owned z.property⟩⟩ : D.OwnPoint)) hv

def graft : Graft D.Index D.X D.B where
  localSys i := (D.pkt i).sys
  port := D.port
  index := D.rank
  up := D.graftUp
  proper := by
    intro i j x h
    change D.graftUp i = some (⟨j,x⟩ : D.OwnPoint) at h
    cases hu : D.up i with
    | none =>
      rw [D.up_graph_of_none hu] at h
      cases h
    | some t =>
      rcases t with ⟨k,z⟩
      rw [D.up_graph_of_some hu] at h
      have he : k = j := congrArg Sigma.fst (Option.some.inj h)
      exact he ▸ D.proper hu
  port_iff := by
    intro i
    change (D.port i).isSome = (D.graftUp i).isSome
    cases hu : D.up i with
    | none => rw [D.up_graph_of_none hu]; simp [port,hu]
    | some x =>
      rcases x with ⟨j,x⟩
      rw [D.up_graph_of_some hu]
      simp [port,hu]

variable (M : Bank P κ m)

structure Admission where
  output : ∀ i, M.MenuChoice (D.scale i)
  embed : ∀ i, (D.pkt i).Emb (output i).val
  startBound : ∀ d, Cardinal.mk (D.Starts d) ≤ d.value
  childBound : ∀ i x d, (D.pkt i).exit x = some d →
    Cardinal.mk (D.Children ⟨i,x⟩) ≤ d.value

namespace Admission
variable {D M} (A : D.Admission M)

def startTickets (d : DegreeCode κ) : D.Starts d ↪ d.value.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp ((A.startBound d).trans_eq (Cardinal.mk_ord_toType _).symm))

def childTickets (x : D.Point) (d : DegreeCode κ) (h : (D.pkt x.1).exit x.2 = some d) :
    D.Children x ↪ d.value.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp ((A.childBound x.1 x.2 d h).trans_eq
    (Cardinal.mk_ord_toType _).symm))

def ticket (i : D.Index) : (D.scale i).value.ord.ToType :=
  if hS : (D.up i).isSome = true then
    let x := (D.up i).get hS
    have h : D.up i = some x := (Option.some_get hS).symm
    A.childTickets x (D.scale i) (D.tie h) ⟨i,h⟩
  else A.startTickets (D.scale i) ⟨i,D.up_none_of_not_isSome hS,rfl⟩

theorem ticket_start (i : D.Index) (h : D.up i = none) :
    A.ticket i = A.startTickets (D.scale i) ⟨i,h,rfl⟩ := by
  unfold ticket
  have hS : (D.up i).isSome ≠ true := by simp [h]
  rw [dite_eq_right hS]
 
theorem ticket_child (i : D.Index) {x : D.Point} (h : D.up i = some x) :
    A.ticket i = A.childTickets x (D.scale i) (D.tie h) ⟨i,h⟩ := by
  unfold ticket
  have hS : (D.up i).isSome = true := by simp [h]
  rw [dite_eq_left hS]
  let y := (D.up i).get hS
  let hy : D.up i = some y := (Option.some_get hS).symm
  change A.childTickets y (D.scale i) (D.tie hy) ⟨i,hy⟩ = _
  have he := D.get_up_some h hS
  have hv : (⟨y,hy⟩ : {z : D.Point // D.up i = some z}) = ⟨x,h⟩ := Subtype.ext he
  exact congrArg (fun z : {z : D.Point // D.up i = some z} =>
    A.childTickets z.val (D.scale i) (D.tie z.property) ⟨i,z.property⟩) hv

structure State (i : D.Index) where
  childOf : Option κ.ord.ToType
  past : List M.Letter
  valid : M.AcceptTail ⟨D.scale i,⟨A.output i,A.ticket i⟩,childOf⟩ past

def State.address {i : D.Index} (s : A.State i) : M.Address :=
  ⟨⟨D.scale i,⟨A.output i,A.ticket i⟩,s.childOf⟩,s.past,s.valid⟩

theorem output_first_bridge (i : D.Index) (h : D.up i = none) :
    Cardinal.mk ((A.output i).val.sys.members (A.output i).val.first) = 2 := by
  have he := Cardinal.mk_congr (CountablePackets.pieceIso (A.embed i).map (A.embed i).onto
    (D.pkt i).first).toEquiv
  rw [(A.embed i).first] at he
  exact he.symm.trans (D.startBridge i h)

def next (i : D.Index) (prior : ∀ j, D.rank j < D.rank i → A.State j) : A.State i :=
  if hS : (D.up i).isSome = true then
    let a := (D.up i).get hS
    have h : D.up i = some a := (Option.some_get hS).symm
    let j := a.1
    let w := prior j (D.proper h)
    let x := (A.embed j).map.point a.2
    have hx : (A.output j).val.exit x = some (D.scale i) :=
      ((A.embed j).labels a.2).trans (D.tie h)
    ⟨some (M.pointCode w.address.tip x),w.address.tip :: w.address.past,w.valid,x,rfl,hx⟩
  else ⟨none,[],rfl,A.output_first_bridge i
    (D.up_none_of_not_isSome hS)⟩

def state (i : D.Index) : A.State i :=
  (measure D.rank).wf.fix A.next i

theorem state_eq (i : D.Index) :
    A.state i = A.next i (fun j _ => A.state j) := by
  exact (measure D.rank).wf.fix_eq A.next i

def addr (i : D.Index) : M.Address := (A.state i).address

theorem addr_start (i : D.Index) (h : D.up i = none) :
    (A.addr i).past = [] := by
  unfold addr
  rw [A.state_eq]
  unfold next
  have hS : (D.up i).isSome ≠ true := by simp [h]
  rw [dite_eq_right hS]
  rfl

theorem addr_child (i : D.Index) {a : D.Point} (h : D.up i = some a) :
    (A.addr i).past = (A.addr a.1).tip :: (A.addr a.1).past ∧
      (A.addr i).tip.childOf =
        some (M.pointCode (A.addr a.1).tip ((A.embed a.1).map.point a.2)) := by
  have hS : (D.up i).isSome = true := by simp [h]
  unfold addr
  rw [A.state_eq i]
  unfold next
  rw [dite_eq_left hS]
  let u := (D.up i).get hS
  have hh : u = a := D.get_up_some h hS
  have hu : D.up i = some u := (Option.some_get hS).symm
  have hd :
      (State.address A ⟨some (M.pointCode (A.addr u.1).tip ((A.embed u.1).map.point u.2)),
        (A.addr u.1).tip :: (A.addr u.1).past,(A.state u.1).valid,
          (A.embed u.1).map.point u.2,rfl,((A.embed u.1).labels u.2).trans (D.tie hu)⟩ :
        M.Address).past = (A.addr a.1).tip :: (A.addr a.1).past := by
    change (A.addr u.1).tip :: (A.addr u.1).past = (A.addr a.1).tip :: (A.addr a.1).past
    rw [hh]
  refine ⟨hd,?_⟩
  change some (M.pointCode (A.addr u.1).tip ((A.embed u.1).map.point u.2)) = _
  rw [hh]
  rfl

#print axioms ticket_start
#print axioms ticket_child
#print axioms addr_start
#print axioms addr_child


abbrev TicketCode := Σ d : DegreeCode κ, d.value.ord.ToType

def decodeTicket (a : M.Address) : TicketCode (κ := κ) := ⟨a.tip.q,a.tip.slot.2⟩

theorem addr_ticket (i : D.Index) : decodeTicket (A.addr i) = ⟨D.scale i,A.ticket i⟩ := rfl

theorem start_ticket_inj (i j : D.Index) (hi : D.up i = none) (hj : D.up j = none)
    (h : decodeTicket (A.addr i) = decodeTicket (A.addr j)) : i = j := by
  let f (z : Σ d : DegreeCode κ, D.Starts d) : TicketCode (κ := κ) :=
    ⟨z.1,A.startTickets z.1 z.2⟩
  have hf : Function.Injective f := by
    rintro ⟨d,x⟩ ⟨e,y⟩ he
    have hh : d = e := congrArg Sigma.fst he
    subst e
    have hxy : A.startTickets d x = A.startTickets d y := eq_of_heq (Sigma.mk.inj he).2
    exact congrArg (Sigma.mk d) ((A.startTickets d).injective hxy)
  have he : f ⟨D.scale i,⟨i,hi,rfl⟩⟩ = f ⟨D.scale j,⟨j,hj,rfl⟩⟩ := by
    rw [A.addr_ticket i,A.addr_ticket j] at h
    simpa only [f,← A.ticket_start i hi,← A.ticket_start j hj] using h
  exact congrArg (fun z : Σ d : DegreeCode κ, D.Starts d => z.2.val) (hf he)

theorem child_ticket_inj (i j : D.Index) {x : D.Point}
    (hi : D.up i = some x) (hj : D.up j = some x)
    (h : decodeTicket (A.addr i) = decodeTicket (A.addr j)) : i = j := by
  let Z := Σ d : {d : DegreeCode κ // (D.pkt x.1).exit x.2 = some d}, D.Children x
  let f (z : Z) : TicketCode (κ := κ) := ⟨z.1.val,A.childTickets x z.1.val z.1.property z.2⟩
  have hf : Function.Injective f := by
    rintro ⟨d,i⟩ ⟨e,j⟩ he
    have hh : d = e := Subtype.ext (congrArg Sigma.fst he)
    subst e
    have hxy : A.childTickets x d.val d.property i = A.childTickets x d.val d.property j :=
      eq_of_heq (Sigma.mk.inj he).2
    exact congrArg (Sigma.mk d) ((A.childTickets x d.val d.property).injective hxy)
  have he : f ⟨⟨D.scale i,D.tie hi⟩,⟨i,hi⟩⟩ = f ⟨⟨D.scale j,D.tie hj⟩,⟨j,hj⟩⟩ := by
    rw [A.addr_ticket i,A.addr_ticket j] at h
    simpa only [f,← A.ticket_child i hi,← A.ticket_child j hj] using h
  exact congrArg (fun z : Z => z.2.val) (hf he)

theorem address_eq {a b : M.Address} (hT : a.tip = b.tip) (hp : a.past = b.past) : a = b := by
  rcases a with ⟨l,k,v⟩
  rcases b with ⟨l',k',v'⟩
  cases hT
  cases hp
  rfl

theorem addr_injective : Function.Injective A.addr := by
  have make (n : ℕ) : ∀ i j : D.Index, (A.addr i).past.length = n →
      A.addr i = A.addr j → i = j := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j hn he
      have hTickets := congrArg (decodeTicket (M := M)) he
      have hPast := congrArg Bank.Address.past he
      cases hi : D.up i with
      | none =>
        cases hj : D.up j with
        | none => exact A.start_ticket_inj i j hi hj hTickets
        | some y =>
          rw [A.addr_start i hi,(A.addr_child j hj).1] at hPast
          cases hPast
      | some x =>
        cases hj : D.up j with
        | none =>
          rw [(A.addr_child i hi).1,A.addr_start j hj] at hPast
          cases hPast
        | some y =>
          have hco := congrArg (fun a : M.Address => a.tip.childOf) he
          rw [(A.addr_child i hi).2,(A.addr_child j hj).2] at hco
          rw [(A.addr_child i hi).1,(A.addr_child j hj).1] at hPast
          obtain ⟨hT,hP⟩ := List.cons.inj hPast
          have hE : A.addr x.1 = A.addr y.1 := address_eq hT hP
          have hlen : (A.addr x.1).past.length < n := by
            rw [(A.addr_child i hi).1,List.length_cons] at hn
            omega
          have hIdx : x.1 = y.1 := ih _ hlen _ _ rfl hE
          have hx : x = y := by
            rcases x with ⟨j,u⟩
            rcases y with ⟨k,v⟩
            change j = k at hIdx
            subst k
            have hPoint : (A.embed j).map.point u = (A.embed j).map.point v :=
              (M.pointCode (A.addr j).tip).injective (Option.some.inj hco)
            exact congrArg (Sigma.mk j) ((A.embed j).map.point.injective hPoint)
          subst y
          exact A.child_ticket_inj i j hi hj hTickets
  exact fun i j he => make _ i j rfl he

#print axioms addr_injective


theorem addr_nonroot_iff (i : D.Index) : (A.addr i).past = [] ↔ D.up i = none := by
  constructor
  · intro he
    cases h : D.up i with
    | none => rfl
    | some x =>
      rw [(A.addr_child i h).1] at he
      cases he
  · exact A.addr_start i

def imageOwned (i : D.Index) (x : D.graft.Owned i) : M.frame.Owned (A.addr i) :=
  ⟨(A.embed i).map.point x.val,by
    change some ((A.embed i).map.point x.val) ≠ M.port (A.addr i)
    unfold Bank.port
    split
    · intro h
      cases h
    · rename_i hn
      have hu : D.up i ≠ none := fun he => hn (A.addr_start i he)
      have hp : D.port i = some (D.pkt i).parent := by
        unfold Demand.port
        cases hh : D.up i with
        | none => exact (hu hh).elim
        | some z => rfl
      have hx : x.val ≠ (D.pkt i).parent := fun hx =>
        x.property ((congrArg some hx).trans hp.symm)
      intro he
      exact hx ((A.embed i).map.point.injective ((Option.some.inj he).trans (A.embed i).root.symm))⟩

theorem target_up {i j : D.Index} {x : D.graft.Owned j} (h : D.up i = some ⟨j,x.val⟩) :
    M.frame.up (A.addr i) = some ⟨A.addr j,A.imageOwned j x⟩ := by
  have hx := D.tie h
  have hv : (A.addr j).tip.Local.exit (A.imageOwned j x).val = some (D.scale i) :=
    ((A.embed j).labels x.val).trans hx
  let w := M.grow (A.addr j) (A.imageOwned j x) hv ⟨A.output i,A.ticket i⟩
  have he : A.addr i = w := by
    apply address_eq
    · change (⟨D.scale i,⟨A.output i,A.ticket i⟩,(A.addr i).tip.childOf⟩ : M.Letter) =
        ⟨D.scale i,⟨A.output i,A.ticket i⟩,some (M.pointCode (A.addr j).tip (A.imageOwned j x).val)⟩
      exact congrArg (Bank.Letter.mk (D.scale i) ⟨A.output i,A.ticket i⟩) (A.addr_child i h).2
    · exact (A.addr_child i h).1
  rw [he]
  exact M.up_grow _ _ _ _

def pointMap : D.graft.Points ↪ M.frame.Points where
  toFun x := ⟨A.addr x.1,A.imageOwned x.1 x.2⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hh
    have hij : i = j := A.addr_injective (congrArg Sigma.fst hh)
    subst j
    have hxy : A.imageOwned i x = A.imageOwned i y := eq_of_heq (Sigma.mk.inj hh).2
    have h := (A.embed i).map.point.injective (congrArg Subtype.val hxy)
    exact congrArg (Sigma.mk i) (Subtype.ext h)

def tagMap : Graft.Tags (B := D.B) ↪ Graft.Tags (B := M.localB) where
  toFun x := ⟨A.addr x.1,(A.embed x.1).map.tag x.2⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hh
    have hij : i = j := A.addr_injective (congrArg Sigma.fst hh)
    subst j
    have hxy : (A.embed i).map.tag x = (A.embed i).map.tag y := eq_of_heq (Sigma.mk.inj hh).2
    exact congrArg (Sigma.mk i) ((A.embed i).map.tag.injective hxy)

theorem point_agrees (a : D.Index) (x : D.X a) :
    A.pointMap (D.graft.pointIn a x) = M.frame.pointIn (A.addr a) ((A.embed a).map.point x) := by
  classical
  by_cases hx : some x = D.port a
  · obtain ⟨t,ht⟩ := D.graft.exists_up hx
    have ha : D.up a = some (⟨t.1,t.2.val⟩ : D.Point) := by
      cases hu : D.up a with
      | none =>
        have hnone : D.port a = none := by simp [Demand.port,hu]
        rw [hnone] at hx
        cases hx
      | some s =>
        rcases s with ⟨j,y⟩
        have hs : D.graft.up a = some (⟨j,⟨y,D.parent_owned hu⟩⟩ : D.graft.Points) :=
          D.up_graph_of_some hu
        have he := Option.some.inj (hs.symm.trans ht)
        exact congrArg (fun z : D.graft.Points => some (⟨z.1,z.2.val⟩ : D.Point)) he
    have hy : x = (D.pkt a).parent := by
      have hPort : D.port a = some (D.pkt a).parent := by simp [Demand.port,ha]
      exact Option.some.inj (hx.trans hPort)
    have htgt : some ((A.embed a).map.point x) = M.frame.port (A.addr a) := by
      have hs : (A.addr a).past ≠ [] := by
        intro hh
        have h := ((A.addr_nonroot_iff a).mp hh).symm.trans ha
        cases h
      change some ((A.embed a).map.point x) = M.port (A.addr a)
      rw [Bank.port,ite_eq_right hs,hy,(A.embed a).root]
      rfl
    have hl : D.graft.pointIn a x = t := Option.some.inj ((D.graft.point_external hx).symm.trans ht)
    have huv : M.frame.up (A.addr a) = some (A.pointMap t) := A.target_up ha
    exact (congrArg A.pointMap hl).trans
      (Option.some.inj ((M.frame.point_external htgt).symm.trans huv)).symm
  · let y : D.graft.Owned a := ⟨x,hx⟩
    change A.pointMap (D.graft.point a y.val) = M.frame.point (A.addr a) (A.imageOwned a y).val
    rw [D.graft.point_owned y,M.frame.point_owned (A.imageOwned a y)]
    rfl

set_option maxHeartbeats 1200000 in
def map : D.graft.gluedSystem.Map M.frame.gluedSystem where
  point := A.pointMap
  tag := A.tagMap
  mapMem := by
    rintro ⟨i,b⟩ x h
    obtain ⟨y,hy,rfl⟩ := h
    rw [A.point_agrees]
    change M.frame.pointIn (A.addr i) ((A.embed i).map.point y) ∈
      M.frame.gluedSystem.members ⟨A.addr i,(A.embed i).map.tag b⟩
    exact (M.frame.glued_mem_exact (A.addr i) ((A.embed i).map.tag b)
      ((A.embed i).map.point y)).mpr ((A.embed i).map.mapMem hy)
  mapEdge := by
    rintro ⟨i,b⟩ x y h
    change (((D.graft.localSys i).piece b).map (D.graft.pointIn i)).Adj x y at h
    obtain ⟨u,v,hLoc,hu,hv⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    subst x
    subst y
    rw [A.point_agrees,A.point_agrees]
    change (M.frame.gluedSystem.piece ⟨A.addr i,(A.embed i).map.tag b⟩).Adj
      (M.frame.pointIn (A.addr i) ((A.embed i).map.point u))
      (M.frame.pointIn (A.addr i) ((A.embed i).map.point v))
    exact (M.frame.glued_local_edges_exact (A.addr i) ((A.embed i).map.tag b) _ _).mpr
      ((A.embed i).map.mapEdge hLoc)
  reflectEdge := by
    rintro ⟨i,b⟩ x y hx hy h
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    rw [A.point_agrees,A.point_agrees] at h
    exact (D.graft.glued_local_edges_exact i b _ _).mpr
      ((A.embed i).map.reflectEdge hu hv
        ((M.frame.glued_local_edges_exact (A.addr i) ((A.embed i).map.tag b) _ _).mp h))

theorem onto_map : CountablePackets.OntoMembers A.map := by
  rintro ⟨i,b⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (A.embed i).onto b ▸ hy
    exact ⟨D.graft.pointIn i u,⟨u,hu,rfl⟩,A.point_agrees i u⟩
  · rintro ⟨y,hy,rfl⟩
    exact A.map.mapMem hy

#print axioms point_agrees
#print axioms onto_map


theorem exact_owned_degree (x : D.graft.Points) (hx : x.2.val ≠ (D.pkt x.1).parent)
    (h : valency D.graft.gluedSystem.graph x = (D.pkt x.1).wanted x.2.val) :
    valency D.graft.gluedSystem.graph x = valency M.frame.gluedSystem.graph (A.pointMap x) := by
  exact h.trans (((A.embed x.1).wanted hx).symm.trans
    (M.receiver_degree (A.addr x.1) (A.imageOwned x.1 x.2)).symm)

theorem fills_owned_star (x : D.graft.Points) (hx : x.2.val ≠ (D.pkt x.1).parent)
    (h : (D.pkt x.1).wanted x.2.val ≤ m) :
    FillsStar D.graft.gluedSystem.graph M.frame.gluedSystem.graph A.map.point x := by
  classical
  rcases x with ⟨i,x⟩
  let y := A.imageOwned i x
  have hWant : (A.addr i).tip.Local.wanted y.val ≤ m :=
    ((A.embed i).wanted hx).trans_le h
  have hs₁ := (A.embed i).full x.val hx h
  have hs₂ := M.receiver_full_internal (A.addr i) y hWant
  apply Set.Subset.antisymm
  · rintro z ⟨w,hw,rfl⟩
    exact A.map.graphHom.map_adj hw
  · intro z hz
    have he : A.pointMap ⟨i,x⟩ = M.frame.pointIn (A.addr i) y.val :=
      (M.frame.point_owned y).symm
    change z ∈ M.frame.gluedSystem.graph.neighborSet (A.pointMap ⟨i,x⟩) at hz
    rw [he,← hs₂] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    change w ∈ (A.output i).val.sys.graph.neighborSet ((A.embed i).map.point x.val) at hw
    rw [← hs₁] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    refine ⟨D.graft.pointIn i v,?_,A.point_agrees i v⟩
    change D.graft.gluedSystem.graph.Adj ⟨i,x⟩ (D.graft.pointIn i v)
    rw [← D.graft.point_owned x]
    obtain ⟨b,hb⟩ := iSup_adj.mp hv
    exact iSup_adj.mpr ⟨⟨i,b⟩,(D.graft.glued_local_edges_exact i b _ _).mpr hb⟩

/-- This is the actual onto-block isometry for a connected admitted
demand; its metric is not the incidence-tree metric. -/
theorem admitted_connected_metric (h : D.graft.gluedSystem.graph.Preconnected) :
    ∃ e : D.graft.gluedSystem.graph ↪g M.frame.gluedSystem.graph,
      (∀ x, e x = A.pointMap x) ∧
      PreservesEDist D.graft.gluedSystem.graph M.frame.gluedSystem.graph e ∧
      (∀ K, OrdinaryBlocks.IsMaximalBlock D.graft.gluedSystem.graph K →
        OrdinaryBlocks.IsMaximalBlock M.frame.gluedSystem.graph (K.map e.toEmbedding)) := by
  let e := CountablePackets.ontoIsometricEmbedding A.map A.onto_map h M.receiver_no_cycle
  refine ⟨e,fun _ => rfl,CountablePackets.preservesEDist_of_onto A.map A.onto_map h M.receiver_no_cycle,?_⟩
  have hS : CycleFree D.graft.gluedSystem.incidence := fun _ c hc =>
    M.receiver_no_cycle (c.map A.map.incidenceHom) (hc.map A.map.incidenceHom_injective)
  have hSN (t : Graft.Tags (B := D.B)) : OrdinaryBlocks.Nonseparable (D.graft.gluedSystem.piece t) :=
    InternalSparse.SplitCompletion.nonseparable_map _ ((D.pkt t.1).whole t.2)
  have hTN (t : Graft.Tags (B := M.localB)) : OrdinaryBlocks.Nonseparable (M.frame.gluedSystem.piece t) :=
    InternalSparse.SplitCompletion.nonseparable_map _ (t.1.tip.Local.whole t.2)
  intro K hK
  obtain ⟨t,he,_⟩ := (InternalSparse.maximal_iff_system_piece _ hS hSN K).mp hK
  have hO := PacketPool.onto_piece_exact A.map A.onto_map t
  have he' : K.map e.toEmbedding = M.frame.gluedSystem.piece (A.map.tag t) :=
    by
      rw [he]
      exact hO
  rw [he']
  exact InternalSparse.nonseparable_piece_maximal M.frame.gluedSystem M.receiver_no_cycle _ (hTN _)

#print axioms exact_owned_degree
#print axioms fills_owned_star
#print axioms admitted_connected_metric

end Admission
end Demand
end
end IU.Root.BlockIncidence.OpenReceiver
