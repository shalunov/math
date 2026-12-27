import PlaySearch824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def counter (W E p d f : M.obj) (side : Bool) :=
  ∃ x r, real M x ∧ real M r ∧ defeat h W E p d x r (M.app f r) side

def validOn (W E p d f : M.obj) :=
  ∀ r, real M r → I M d r r → ∀ x, real M x → ∀ side : Bool,
    (onBit M (M.app f r) (zero h) ↔ side = true) →
    follows h W E (M.app f r) x side → (I M p x r ↔ side = true)

theorem no_counter (W E p d f : M.obj) :
    validOn h W E p d f ↔ ∀ side, ¬ counter h W E p d f side := by
  constructor
  · rintro g side ⟨x,r,rx,rr,dom,loss,sel,play⟩
    have v := (g r rr dom x rx side sel play).symm.trans loss
    cases side <;> simp at v
  · intro g r rr dom x rx side sel play
    apply Classical.byContradiction
    intro b
    apply g side
    refine ⟨x,r,rx,rr,dom,?_,sel,play⟩
    cases side <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
      iff_false,iff_true]
    exact Classical.byContradiction b

theorem exact_search {W E p q d f : M.obj} {D : System M} (side : Bool)
    (cp : code M p) (rq : represented M q f) (cd : code M d)
    (w : works M W) (t : scheme h D p q d) :
    (∃ U, sat D U ∧ Layer.cover (row h) (pins h W E side true) (pins h W E side false)
      (Holds M U)) ↔ counter h W E p d f side := by
  constructor
  · rintro ⟨U,v,b⟩
    obtain ⟨X,Y,Z,a⟩ := unpack h U v.1
    obtain ⟨x,r,rx,rr,c⟩ := decode_bank h t v a
    exact ⟨x,r,rx,rr,(play_iff h w rx (controls h cp rq cd rx rr a c)).mp b⟩
  · rintro ⟨x,r,rx,rr,b⟩
    obtain ⟨X,Y,Z,c⟩ := compute h cp rq.2.1 cd rx rr
    obtain ⟨U,a,v⟩ := encode_bank h t c
    exact ⟨U,v,(play_iff h w rx (controls h cp rq cd rx rr a c)).mpr b⟩
end Brief824.Game
