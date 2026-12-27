import Strategy824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable {W E s S x p f d : M.obj} {side : Bool}

theorem strategy_unique (w : works M W) {T : M.obj}
    (a : strategy M S) (b : strategy M T) (u : describes h W s S) (v : describes h W s T) :
    S = T := by
  obtain ⟨H,e,m⟩ := a
  obtain ⟨J,g,k⟩ := b
  have l := h.ext H J fun t => (e t).trans (g t).symm
  subst J
  apply h.graph_ext m k
  intro t z
  obtain ⟨i,c⟩ := key_total h w e t z
  exact (u t i c).trans (v t i c).symm

theorem ordinary_play (w : works M W) (m : strategy M S) (g : describes h W s S) (rx : real M x) :
    follows h W E s x side ↔ obeys M E S x side := by
  constructor
  · intro play n own t mt b
    obtain ⟨k,e⟩ := hist_exists h w rx n
    obtain ⟨H,u,a⟩ := m
    have eq := g t _ ⟨n,k,mt,(history_of_initial (n := n) (k := k) b).mp e,rfl⟩
    apply h.bit_present (a.2 _ ((u t).mpr ⟨n,mt⟩)).1 (rx.2 _ n.property).1
    rw [eq]
    exact play _ own k e
  · intro play n own k e
    obtain ⟨t,mt,b⟩ := initial h rx n
    have eq := g t _ ⟨n,k,mt,(history_of_initial (n := n) (k := k) b).mp e,rfl⟩
    unfold onBit
    rw [← eq,play n own t mt b]

def wins (M : Sets.{u}) (E p r S : M.obj) (side : Bool) :=
  ∀ x, real M x → obeys M E S x side → (I M p x r ↔ side = true)

def chooses (W E p d f : M.obj) :=
  ∀ r, real M r → I M d r r →
    ∃ (side : Bool) (S : M.obj), (onBit M (M.app f r) (zero h) ↔ side = true) ∧
      strategy M S ∧ describes h W (M.app f r) S ∧ wins M E p r S side

theorem chooses_iff (w : works M W) (mf : Word.realMap M f) :
    chooses h W E p d f ↔ validOn h W E p d f := by
  constructor
  · intro c r rr dom x rx side z play
    obtain ⟨a,S,sel,m,g,v⟩ := c r rr dom
    have eq : side = a := by
      have e := z.symm.trans sel
      cases side <;> cases a <;> simp_all
    subst a
    exact v _ rx ((ordinary_play h w m g rx).mp play)
  · intro a r rr dom
    obtain ⟨S,m,g⟩ := as_strategy h w (Word.image mf rr)
    obtain ⟨side,z⟩ : ∃ t : Bool, onBit M (M.app f r) (zero h) ↔ t = true := by
      by_cases u : onBit M (M.app f r) (zero h)
      · exact ⟨true,iff_of_true u rfl⟩
      · exact ⟨false,iff_of_false u Bool.false_ne_true⟩
    exact ⟨side,S,z,m,g,fun x rx b => a r rr dom x rx side z ((ordinary_play h w m g rx).mpr b)⟩
end Brief824.Game
