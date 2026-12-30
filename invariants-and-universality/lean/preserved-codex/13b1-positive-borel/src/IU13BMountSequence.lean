import IU13BMountMaps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}

def LiftedSeq (M : ZFCModel.{0}) (X w Λ K u l : M.obj) :=
  ∀ n, M.mem n X → M.mem n w → ∃ a, M.mem a X ∧ graphIn M X u n a ∧
    ∃ p, M.mem p X ∧ OrderedIn M X p n a ∧
    ∃ B, M.mem B X ∧ graphIn M X K p B ∧ PrefixAt M X Λ l n B

def BaseSeq (M : ZFCModel.{0}) (X w κ u v : M.obj) :=
  ∀ n, M.mem n X → M.mem n w → ∃ a, M.mem a X ∧ graphIn M X u n a ∧ PrefixAt M X κ v n a

theorem lifted_iff (h : FiniteCore M X) (lx : M.mem Λ X) (kx : M.mem K X)
    (ux : M.mem u X) (cx : M.mem C X) (m : M.Map u M.omega C) :
    LiftedSeq M X M.omega Λ K u l ↔
    ∀ n, M.mem n M.omega → ∃ B, M.atPair K (M.ordered n (M.app u n)) B ∧ PrefixIn M Λ l n B := by
  constructor
  · intro q n nw
    have nx := h.trans _ h.nat _ nw
    obtain ⟨a,ax,r,p,px,t,B,bx,s,b⟩ := q _ nx nw
    have eq := map_at m ((graphIn_iff h.trans ux nx ax).mp r)
    rw [eq,←(ordered_in_iff h.trans px nx ax).mp t]
    exact ⟨B,(graphIn_iff h.trans kx px bx).mp s,(prefix_iff h.trans lx nx bx).mp b⟩
  intro q n nx nw
  obtain ⟨B,s,b⟩ := q _ nw
  have bx := edge_mem h.trans kx s
  have ax := h.trans _ cx _ (m.2 _ nw).1
  have px := h.ordered nx ax
  exact ⟨_,ax,(graphIn_iff h.trans ux nx ax).mpr (m.2 _ nw).2,
    _,px,(ordered_in_iff h.trans px nx ax).mpr rfl,B,bx,
    (graphIn_iff h.trans kx px bx).mpr s,(prefix_iff h.trans lx nx bx).mpr b⟩

theorem base_iff (h : FiniteCore M X) (kx : M.mem κ X)
    (ux : M.mem u X) (cx : M.mem C X) (m : M.Map u M.omega C) :
    BaseSeq M X M.omega κ u v ↔
    ∀ n, M.mem n M.omega → PrefixIn M κ v n (M.app u n) := by
  constructor
  · intro q n nw
    have nx := h.trans _ h.nat _ nw
    obtain ⟨a,ax,r,b⟩ := q _ nx nw
    rw [map_at m ((graphIn_iff h.trans ux nx ax).mp r)]
    exact (prefix_iff h.trans kx nx ax).mp b
  intro q n nx nw
  have ax := h.trans _ cx _ (m.2 _ nw).1
  exact ⟨_,ax,(graphIn_iff h.trans ux nx ax).mpr (m.2 _ nw).2,(prefix_iff h.trans kx nx ax).mpr (q _ nw)⟩
end IU13B1.Neeman
