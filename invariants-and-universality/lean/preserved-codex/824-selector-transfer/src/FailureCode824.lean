import PortCodes824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable {W E p q d f : M.obj}

/-- A single ordinary two-input Borel code retains the play and parameter
separately. It tests exactly a defeat by this play, including the domain
condition and the side read from the selector. -/
def testCode (W E p d f : M.obj) (side : Bool) (c : M.obj) :=
  Borel h c ∧ ∀ x r, real M x → real M r →
    (accepts (decode h c) x r (zero h) ↔ defeat h W E p d x r (M.app f r) side)

theorem failure_code (cp : code M p) (cq : represented M q f) (cd : code M d)
    (w : works M W) (E : M.obj) (side : Bool) :
    ∃ c, testCode h W E p d f side c := by
  obtain ⟨v,cv,a⟩ := wires h cp cq cd
  obtain ⟨t,ct,b⟩ := conjunction h cv (pins_in h W E side true) (pins_in h W E side false)
  obtain ⟨k,ck,g⟩ := Word.anyOf h ct (row_in h)
  have all : RelIn M (fun _ _ => True) :=
    rel_by h _ (.eq 0 0) (fun _ => M.empty) (fun _ _ _ => iff_of_true rfl trivial)
  obtain ⟨l,cl,j⟩ := conjunction h ck all (blank_in h)
  obtain ⟨c,o,m⟩ := to_plain h cl
  refine ⟨c,o,?_⟩
  intro x r rx rr
  obtain ⟨U,u,y⟩ := a x r rx rr
  have z : (fun i : O M => eval M v x r i.val) = Holds M U := funext fun i => propext (u i).symm
  rw [m _ _ rx rr,j _ _ rx rr,← play_iff h w rx y]
  constructor
  · intro e n
    obtain ⟨l,u',e'⟩ := (g _ _ rx rr n).mp (e.1 n trivial)
    rw [b _ _ rx rr,z] at e'
    exact ⟨l,u',e'⟩
  · intro e
    refine ⟨?_,fun _ => False.elim⟩
    intro n _
    obtain ⟨l,y',s⟩ := e n
    rw [g _ _ rx rr]
    refine ⟨l,y',?_⟩
    rw [b _ _ rx rr,z]
    exact s

theorem failure_exact {side : Bool} {c : M.obj} (e : testCode h W E p d f side c) :
    counter h W E p d f side ↔ ∃ r, real M r ∧
      ∃ x, real M x ∧ accepts (decode h c) x r (zero h) := by
  constructor
  · rintro ⟨x,r,rx,rr,a⟩
    exact ⟨r,rr,x,rx,(e.2 _ _ rx rr).mpr a⟩
  · rintro ⟨r,rr,x,rx,a⟩
    exact ⟨x,r,rx,rr,(e.2 _ _ rx rr).mp a⟩
end Brief824.Game
