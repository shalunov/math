import GlassTopology1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Glass
open Tail (Book)
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w u' i' j' : V.obj}
open IU16410 (FiniteSet)
namespace System
variable {s : System V}

abbrev code (s : System V) := s.coded_size.1

theorem axioms (g : Generic s.order G) (h : o ∈ G) : (carrier s.code g o).ZFC :=
  zfc_of_preservation _ _ h (ccc_preserves _ _ h s.chain)

abbrev space (g : Generic s.order G) (h : o ∈ G) := model _ _ _ (axioms g h)

theorem fields (g : Generic s.order G) (h : o ∈ G) (a : s.order.valid p) :
    grid (space g h) (inc g o p) = inc g o (grid V p) ∧
    opens (space g h) (inc g o p) = inc g o (opens V p) := by
  let E := space g h
  have j (x y) : inc g o (V.ordered x y) = E.ordered (inc g o x) (inc g o y) :=
    inc_ordered s.code g h _ _
  change grid E _ = _ ∧ opens E _ = _
  rw [a.1.1]
  simp only [record,opens,grid,j,π₀_pair,π₁_pair]
  erw [π₀_pair E,π₁_pair E,π₀_pair E]
  exact ⟨rfl,rfl⟩

theorem lit_entry (g : Generic s.order G) (h : o ∈ G) (a : s.order.valid p) :
    entry (space g h) (opens (space g h) (inc g o p)) (inc g o n) (inc g o m)
      (inc g o k) (inc g o l) ↔ entry V (opens V p) n m k l := by
  rw [(fields g h a).2]
  have j (x y) : inc g o (V.ordered x y) =
      (space g h).ordered (inc g o x) (inc g o y) := inc_ordered s.code g h _ _
  unfold entry row
  rw [←j,←j,←j]
  exact inc_mem s.code g h _ _

theorem labels (g : Generic s.order G) (h : o ∈ G) {F : g.Domain}
    (b : ∀ t, g.mem t F ↔ ∃ q ∈ G, inc g o q = t) :
    let E := space g h
    ∃ L, E.Map L E.omegaTwo (E.power E.omega) ∧
      ∀ i k, V.mem i V.omegaTwo → V.mem k V.omega →
        (E.mem (inc g o k) (E.ev L (inc g o i)) ↔ Light V G i k) := by
  let E := space g h
  obtain ⟨L,l,v⟩ := assemble E E.omegaTwo (R:=fun i k => ∃ p, E.mem p F ∧
    bit E (grid E p) i k (inc g o V.one)) (by cells1634)
  refine ⟨_,l,?_⟩
  intro i k hi hk
  have j : E.ordered (inc g o i) (inc g o k) = inc g o (V.ordered i k) :=
    (inc_ordered s.code g h _ _).symm
  rw [v (inc g o i) ((inc_mem s.code g h _ _).mpr hi) (inc g o k) ((inc_mem s.code g h _ _).mpr hk)]
  constructor
  · rintro ⟨p,hp,t⟩
    obtain ⟨q,hq,rfl⟩ := (b _).mp hp
    unfold bit at t
    rw [(fields g h (g.valid _ hq)).1,j] at t
    exact ⟨_,hq,(inc_entry s.code g h _ _ _).mp t⟩
  rintro ⟨q,hq,t⟩
  refine ⟨_,(b _).mpr ⟨q,hq,rfl⟩,?_⟩
  unfold bit
  rw [(fields g h (g.valid _ hq)).1,j]
  exact (inc_entry s.code g h _ _ _).mpr t

theorem windows (g : Generic s.order G) (h : o ∈ G) {F U W : g.Domain}
    (b : ∀ t, g.mem t F ↔ ∃ q ∈ G, inc g o q = t)
    (a : ∀ k, V.mem k V.omega → (g.mem (inc g o k) U ↔ Light V G x k))
    (d : ∀ l, V.mem l V.omega → (g.mem (inc g o l) W ↔ Light V G y l)) :
    Window (space g h) F (inc g o n) (inc g o m) U W ↔ Lit V G n m x y := by
  constructor
  · rintro ⟨p,hp,k,l,hk,hl,w,u,v⟩
    obtain ⟨q,hq,rfl⟩ := (b _).mp hp
    obtain ⟨k,hk₀,rfl⟩ := (inc_members g h V.omega _).mp hk
    obtain ⟨l,hl₀,rfl⟩ := (inc_members g h V.omega _).mp hl
    exact ⟨_,hq,_,_,(lit_entry g h (g.valid _ hq)).mp w,(a _ hk₀).mp u,(d _ hl₀).mp v⟩
  rintro ⟨q,hq,k,l,w,u,v⟩
  have j := g.valid _ hq
  obtain ⟨_,_,hk,hl⟩ := j.1.2.2.1.read w
  exact ⟨_,(b _).mpr ⟨q,hq,rfl⟩,inc g o k,inc g o l,(inc_mem s.code g h _ _).mpr hk,(inc_mem s.code g h _ _).mpr hl,
    (lit_entry g h j).mpr w,(a _ hk).mpr u,(d _ hl).mpr v⟩

end System
end Glass
end
end IU1634.Native
