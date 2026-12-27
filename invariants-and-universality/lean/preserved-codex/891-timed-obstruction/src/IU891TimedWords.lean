import IU891TimedAD
import IU892MBorel

/-! Short graphs and full scripts in the actual membership structure. -/
open IU823FO IU881 Classical
open IU.SmallTests (OP Get MapTo PowerOf ProductOf AgreeBefore SameAt FirstStrategy SecondStrategy)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800
variable {M : Model.{u}}

open IU.SmallTests (Binary CantorSpace Word)
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
variable {a b c t r x n : M.obj}

theorem two_eq (hb : Binary b) : b = M.two := by
  obtain ⟨z,o,e,p,q⟩ := hb
  rw [succ_eq M q,succ_eq M p,empty_eq M e]
  rfl

theorem two_binary (M : Model.{u}) : Binary M.two :=
  ⟨M.empty,M.one,M.empty_spec,ReverseZF.succ_spec M _,ReverseZF.succ_spec M _⟩

theorem cantor_iff (hc : CantorSpace c M.omega) (x : M.obj) :
    M.mem x c ↔ Maps M M.omega M.two x := by
  obtain ⟨b,hb,p⟩ := hc
  rw [two_eq hb] at p
  exact (p x).trans map_iff

theorem short_exists (hr : Maps M M.omega M.two r) (hn : M.mem n M.omega) :
    ∃ t, MapTo t n M.two ∧ IU.SmallTests.Sub t r := by
  have v := (V.const r).rd (V.root M)
  have g : Maps M n M.two (graphOn M n (read M r)) :=
    maps_graph v (fun i hi => hr.2 i (InvariantsUniversality.Internal884.nat_sub
      (M:=M.obj) n hn i hi))
  refine ⟨_,map_iff.mpr g,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := (mem_graph n v p).mp hp
  refine (hr.1 _).mpr ⟨i,?_,rfl⟩
  exact InvariantsUniversality.Internal884.nat_sub (M:=M.obj) n hn i hi

theorem extend_short (ht : MapTo t n M.two) :
    ∃ r, Maps M M.omega M.two r ∧ ∀ i, M.mem i n → M.mem i M.omega →
      Get r i (read M t i) := by
  let k := fun i => if M.mem i n then read M t i else M.empty
  have v : V (base M) k := by unfold k; apply V.ite <;> fd
  have z : M.mem M.empty M.two := IU823FO.ltS.mpr (zle (1 : N M))
  have g : Maps M M.omega M.two (graphOn M M.omega k) := by
    apply maps_graph v
    intro i _
    unfold k
    split
    · exact (map_iff.mp ht).2 i (by assumption)
    · exact z
  refine ⟨_,g,fun i hi hw => get_iff.mpr ((mem_graph _ v _).mpr ⟨i,hw,?_⟩)⟩
  unfold k
  rw [ite_eq_left hi]

theorem word_extends (h : Word t M.omega) :
    ∃ n r, M.mem n M.omega ∧ MapTo t n M.two ∧ Maps M M.omega M.two r ∧ IU.SmallTests.Sub t r := by
  obtain ⟨b,n,hb,hn,ht⟩ := h
  rw [two_eq hb] at ht
  obtain ⟨r,g,hg⟩ := extend_short ht
  refine ⟨n,r,hn,ht,g,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := ((map_iff.mp ht).1 p).mp hp
  exact get_iff.mp (hg i hi (InvariantsUniversality.Internal884.nat_sub
    (M:=M.obj) n hn i hi))

theorem prefix_read (ht : MapTo t n M.two) (hr : Maps M M.omega M.two r)
    (u : IU.SmallTests.Sub t r) (hx : Maps M M.omega M.two x) :
    IU.SmallTests.Sub t x ↔ ∀ i, M.mem i n → ∀ b, Get x i b ↔ Get r i b := by
  constructor
  · intro e i hi b
    obtain ⟨v,hv⟩ := ht.total hi
    have xr : Get x i v := get_iff.mpr (e _ (get_iff.mp hv))
    have rr : Get r i v := get_iff.mpr (u _ (get_iff.mp hv))
    exact ⟨fun h => (map_iff.mpr hx).single xr h ▸ rr,
           fun h => (map_iff.mpr hr).single rr h ▸ xr⟩
  · intro h p hp
    obtain ⟨i,j,hi,e⟩ := ht.1.1 p hp
    have k := (h _ hi j).mpr ⟨p,e,u p hp⟩
    rw [op_iff.mp e]
    exact get_iff.mp k

end IU891.Timed
