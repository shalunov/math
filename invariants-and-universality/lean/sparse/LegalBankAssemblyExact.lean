module
public import MixedReceiverExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Bank
open PacketGraft MenuNormalization MenuGraft OpenMenu CountablePackets
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (M : Bank P κ m)

def supportRename {X Y : Type u} (G : SimpleGraph X) (f : X ↪ Y) :
    G.induce G.support ≃g (G.map f).induce (G.map f).support where
  toEquiv := Equiv.ofBijective (fun x =>
    ⟨f x.val,by obtain ⟨y,hy⟩ := x.property; exact ⟨f y,(map_adj f _ _ _).mpr ⟨_,_,hy,rfl,rfl⟩⟩⟩)
    ⟨fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)),by
      rintro ⟨y,⟨z,hz⟩⟩
      obtain ⟨x,w,hw,he,_⟩ := (map_adj f _ _ _).mp hz
      exact ⟨⟨x,hw.left_mem_support⟩,Subtype.ext he⟩⟩
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      obtain ⟨u,v,h,hu,hv⟩ := (map_adj f _ _ _).mp h
      change G.Adj x.val y.val
      exact (f.injective hu) ▸ (f.injective hv) ▸ h
    · exact fun h => (map_adj f _ _ _).mpr ⟨_,_,h,rfl,rfl⟩

def neighborRename {X Y : Type u} (G : SimpleGraph X) (f : X ↪ Y) (x : X) :
    G.neighborSet x ≃ (G.map f).neighborSet (f x) :=
  Equiv.ofBijective (fun y => ⟨f y.val,(map_adj f _ _ _).mpr ⟨_,_,y.property,rfl,rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)),by
      rintro ⟨y,hy⟩
      obtain ⟨u,v,h,hu,hv⟩ := (map_adj f _ _ _).mp hy
      exact ⟨⟨v,(f.injective hu) ▸ h⟩,Subtype.ext hv⟩⟩

theorem owned_of_not_parent (a : M.Address) (x : M.localX a) (hx : x ≠ a.tip.Local.parent) :
    some x ≠ M.frame.port a := by
  change some x ≠ M.port a
  unfold Bank.port
  split
  · intro h
    cases h
  · exact fun h => hx (Option.some.inj h)

theorem port_of_nonstart (a : M.Address) (h : a.past ≠ []) :
    M.frame.port a = some a.tip.Local.parent := by
  exact ite_eq_right h

theorem parent_valency_nonstart (a : M.Address) (h : a.past ≠ []) :
    valency M.frame.gluedSystem.graph (M.frame.pointIn a a.tip.Local.parent) = a.tip.q.value := by
  have hi : some a.tip.Local.parent = M.frame.port a := (M.port_of_nonstart a h).symm
  have hp := M.frame.point_external hi
  let p := M.frame.pointIn a a.tip.Local.parent
  have hd : p.1.tip.Local.exit p.2.val = some a.tip.q :=
    (M.up_data (show M.up a = some p from hp)).2.2
  exact (M.receiver_degree p.1 p.2).trans (by
    unfold Packet.wanted
    rw [hd]
    rfl)

theorem start_bridge_size (a : M.Address) (h : a.past = []) :
    Cardinal.mk (a.tip.Local.sys.members a.tip.Local.first) = 2 := by
  have he := a.valid
  rw [h] at he
  exact he.2

theorem parent_below_two_at_start (a : M.Address) (h : a.past = []) :
    valency M.frame.gluedSystem.graph (M.frame.pointIn a a.tip.Local.parent) ≤ 2 := by
  have hP : M.frame.port a = none := ite_eq_left h
  let x : M.frame.Owned a := ⟨a.tip.Local.parent,by rw [hP]; intro h; cases h⟩
  have he : valency M.frame.gluedSystem.graph (M.frame.pointIn a a.tip.Local.parent) =
      a.tip.Local.wanted a.tip.Local.parent :=
    (congrArg (valency M.frame.gluedSystem.graph) (M.frame.point_owned x)).trans (M.receiver_degree a x)
  rw [he]
  change a.tip.Local.wanted a.tip.Local.parent ≤ 2
  unfold Packet.wanted
  rw [a.tip.Local.parentLabel]
  change valency a.tip.Local.sys.graph a.tip.Local.parent ≤ 2
  let f (y : a.tip.Local.sys.graph.neighborSet a.tip.Local.parent) :
      a.tip.Local.sys.members a.tip.Local.first :=
    ⟨y.val,by
      obtain ⟨t,ht⟩ := iSup_adj.mp y.property
      have he := (a.tip.Local.parentOnly t).mp (a.tip.Local.sys.supported ht).1
      exact he ▸ (a.tip.Local.sys.supported ht).2⟩
  exact (Cardinal.mk_le_of_injective (f:=f) (fun _ _ h => Subtype.ext (congrArg (fun y : a.tip.Local.sys.members a.tip.Local.first => y.val) h))).trans_eq
    (M.start_bridge_size a h)

theorem assembled_shape (h₂ : 2 ≤ m) : Shape M.frame.gluedSystem.graph P m := by
  intro K hK
  obtain ⟨⟨a,b⟩,he,_⟩ := M.receiver_exact_blocks K |>.mp hK
  rw [he]
  let A := a.tip.Local
  let G := A.sys.piece b
  let f := M.frame.pointIn a
  let U := M.frame.gluedSystem.graph
  change LegalBlock U P m (G.map f)
  have hSize : Cardinal.mk (G.map f).support = Cardinal.mk (A.sys.members b) :=
    (Cardinal.mk_congr (supportRename G f).toEquiv).symm.trans
      (congrArg (fun s : Set (M.localX a) => Cardinal.mk s) (A.clears b).symm)
  refine ⟨(P.invariant (supportRename G f)).mp (A.palette b),
    fun hm => (hSize.trans_le (A.finiteCut hm b)),?_⟩
  intro z hz
  obtain ⟨w,hz⟩ := hz
  obtain ⟨x,y,h,he,_⟩ := (map_adj f _ _ _).mp hz
  subst z
  have hMem : x ∈ A.sys.members b := A.sys.supported h |>.1
  have hDeg : valency G x = valency (G.map f) (f x) := Cardinal.mk_congr (neighborRename G f x)
  rw [hSize,← hDeg]
  by_cases hx : x = A.parent
  · subst x
    have hB : b = A.first := (A.parentOnly b).mp hMem
    by_cases ha : a.past = []
    · have hD := M.parent_below_two_at_start a ha
      rw [hB,M.start_bridge_size a ha]
      exact ⟨h₂.trans (le_max_left _ _),fun hh => (hh.not_ge (hD.trans h₂)).elim⟩
    · rw [M.parent_valency_nonstart a ha]
      exact ⟨((Cardinal.mk_subtype_le _).trans A.point_bound).trans (le_max_right _ _),
        fun _ => by
          change valency (A.sys.piece b) A.parent < a.tip.q.value
          rw [hB]
          exact (Cardinal.mk_le_mk_of_subset (fun _ h => A.sys.piece_le _ h)).trans_lt A.parentBelow⟩
  · let x' : M.frame.Owned a := ⟨x,M.owned_of_not_parent a x hx⟩
    have hD : valency U (f x) = A.wanted x :=
      (congrArg (valency U) (M.frame.point_owned x')).trans (M.receiver_degree a x')
    rw [hD]
    exact A.legal b x hMem hx

#print axioms assembled_shape
end
end IU.Root.BlockIncidence.OpenReceiver.Bank
