import IU11122OpenTagTrace

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {x y c S i K H l r p n e L U : V.obj}

/-- One interpretation on the whole signed carrier. The event graph
and its measurable union live in the interpreting model. -/
structure OpenRecipeRun (V : ZFCModel.{0}) (S c K H p L U : V.obj) : Prop where
  events : EventList V K H c p L
  decoded : ∀ n, V.mem n V.omega → OpenDecode V S (V.app p n) (V.app L n)
  measured : V.mem U c
  union : UnionSeq V.toSets L U
  literal : ∀ x, V.mem x U ↔ V.mem x S ∧
    ∃ n l r, V.mem n V.omega ∧ V.app p n = openPair V l r ∧ OpenTest V l r x
  padded : (∀ n, V.mem n V.omega → V.app p n = openPad V) →
    (∀ n, V.mem n V.omega → V.app L n = V.empty) ∧ U = V.empty

theorem interpret_open_recipe (rc : Rays V S c) (book : OpenBook V S c K H)
    (mp : V.Map p V.omega K) : ∃ L U, OpenRecipeRun V S c K H p L U := by
  obtain ⟨L,ls,decoded⟩ := make_event_list book mp
  obtain ⟨U,mu,un⟩ := union_event rc.1 ls.2.1
  refine ⟨L,U,ls,decoded,mu,un,?_,?_⟩
  · intro x
    rw [un]
    constructor
    · rintro ⟨n,mn,mx⟩
      obtain ⟨sx,l,r,eq,test⟩ := (decoded _ mn x).mp mx
      exact ⟨sx,n,l,r,mn,eq,test⟩
    rintro ⟨sx,n,l,r,mn,eq,test⟩
    exact ⟨n,mn,(decoded _ mn x).mpr ⟨sx,l,r,eq,test⟩⟩
  intro pad
  have nil (n) (mn : V.mem n V.omega) : V.app L n = V.empty := by
    have dec := decoded n mn
    rw [pad n mn] at dec
    exact decode_pad_iff.mp dec
  refine ⟨nil,empty_bound (V := V) ?_⟩
  intro x mx
  obtain ⟨n,mn,m⟩ := (un x).mp mx
  rwa [nil n mn] at m

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- A repeated tag is read at every position. No enumeration of the
distinct events, or check of the ground event list, is needed. -/
theorem open_position_trace {S' c' K' H' L' U' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y)
    (book : OpenBook V S c K H)
    (ground : OpenRecipeRun V S c K H p L U)
    (fresh : OpenRecipeRun 𝓔 S' c' K' H' (ι p) L' U')
    (mn : V.mem n V.omega) (mx : V.mem x S) :
    (𝓔).mem (ι x) ((𝓔).app L' (ι n)) ↔ V.mem x (V.app L n) := by
  have mn' : (𝓔).mem (ι n) (𝓔).omega := (old_iff P gen _ _).mpr mn
  have dec := fresh.decoded _ mn'
  rw [check_app P gen ground.events.1 mn] at dec
  exact open_decode_trace P gen hs hs' ((book.1 _).mp (ground.events.1.2 n mn).1)
    (ground.decoded _ mn) dec mx

theorem open_union_trace {S' c' K' H' L' U' : (𝓔).obj}
    (hs : ∀ x, V.mem x S ↔ SignedCut V x)
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y)
    (book : OpenBook V S c K H)
    (ground : OpenRecipeRun V S c K H p L U)
    (fresh : OpenRecipeRun 𝓔 S' c' K' H' (ι p) L' U')
    (mx : V.mem x S) : (𝓔).mem (ι x) U' ↔ V.mem x U := by
  refine (fresh.union (ι x)).trans (Iff.trans ?_ (ground.union x).symm)
  constructor
  · rintro ⟨m,mm,hit⟩
    obtain ⟨n,mn,rfl⟩ := (old_members P gen V.omega _).mp mm
    exact ⟨n,mn,(open_position_trace P gen hs hs' book ground fresh mn mx).mp hit⟩
  rintro ⟨n,mn,hit⟩
  exact ⟨ι n,(old_iff P gen n V.omega).mpr mn,
    (open_position_trace P gen hs hs' book ground fresh mn mx).mpr hit⟩

end
end IU11122
