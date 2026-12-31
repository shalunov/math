import MartinLR.Grid.Records
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 230000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Reader
open Computes
variable {X Y w : Real M} {s p : N M} {E : Entries M}

theorem valid (u : Coherent E f X) : Issue.Sound E (Issue.run (requests f) X) := by
  constructor
  · intro s k p h
    rw [read_requests] at h
    have b := (ticket_valid h).2
    rw [read_requests,read_requests,u.progress _ _ _ _ b _ (le_of_lt (next _)) _ (refl _)]
  intro s k p h
  rw [read_requests] at h
  obtain ⟨a,v⟩ := ticket_valid h
  obtain ⟨_,_,l,z,Y,q,g⟩ := u.geometry _ _ _ _ v
  obtain ⟨r,e⟩ := root_exponent (k:=S k) (ltS.mpr (zle _))
  rw [read_requests,ticket,ite_eq_left (And.intro a v)]
  simp only [Issue.depthOf,hi_cp]
  exact ⟨l,Y,extend_path a q (ll (leP _ _) (z r e)) g⟩

theorem search (u : Positive w f) : Issue.Search w (requests f) := by
  refine ⟨requestsPC u.comp,fun X => ?_,?_⟩
  · obtain ⟨E,h⟩ := u.coherent X
    exact ⟨E,valid h⟩
  intro X Y n q s k p a b
  rw [read_requests] at a b
  obtain ⟨c,v⟩ := ticket_valid a
  rw [ticket,ite_eq_left (And.intro c v),Issue.lengthOf,hi_cp,lo_cp] at b
  rw [read_requests,read_requests,u.locality X Y _ _ _ _ v (b.symm ▸ q)]

/-- The reader reaches the particular terminal by positive evidence.
    The single stage is allowed to depend on the actual tree and tape.
    No negative crossing test occurs in the reader. -/
structure Appears (T : Tree M) (X : Real M) (k : N M) (f : Fn M) : Prop where
  lens : Inside T.lengths
  longer : ∀ i, i < T.last → T.lengths i < T.lengths (S i)
  size : ∀ i, i < T.last → T.len i*pow (T.depth i) = pow T.p*T.root
  wordDepth : ∀ i, i ≤ T.last → lo (T.word i) = T.depth i
  replay : ∃ p s, previous k p = p ∧ ∀ i, i ≤ T.last →
    let v := read f X k s p i
    present v ∧ parent v = T.p ∧ word v = T.word i ∧
      len v = T.lengths i ∧ right v = T.right i

theorem tickets {T : Tree M} (a : Appears T X k f) :
    T.Tickets (Issue.run (requests f) X) k := by
  obtain ⟨p,s,b,h⟩ := a.replay
  refine ⟨a.lens,a.longer,fun i l => ⟨a.size _ l,s,append k p i,?_⟩⟩
  obtain ⟨c,j,r⟩ := append_at k p i
  obtain ⟨v,_,w,n,_⟩ := h _ (le_of_lt l)
  rw [read_requests,r,j,b,ticket,ite_eq_left (And.intro c v),n,
    depth,w,a.wordDepth i (le_of_lt l)]

end Schedule.Reader

end MartinLR.Grid
