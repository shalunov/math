import FragRegular
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

/-- A binary rule may return a whole internally countable fibre. -/
def Rule (V : ZFCModel.{0}) (H f : V.obj) :=
  ∀ x y, V.mem x H → V.mem y H → ∀ A,
    (∀ z, V.mem z A ↔ V.mem z H ∧ V.atPair f (V.ordered x y) z) → Count V A

def Step (V : ZFCModel.{0}) (H f A B : V.obj) :=
  V.sub A B ∧ ∀ x y z, V.mem x A → V.mem y A → V.mem z H →
    V.atPair f (V.ordered x y) z → V.mem z B

def Closed (V : ZFCModel.{0}) (H f A : V.obj) := Step V H f A A

theorem rule_fiber (h : Rule V H f) (u : V.mem x H) (v : V.mem y H) :
    ∃ A, Count V A ∧ ∀ z, V.mem z A ↔ V.mem z H ∧ V.atPair f (V.ordered x y) z := by
  obtain ⟨A,s⟩ := V.cut H (push f (V.env (V.ordered x y)))
    (fun e => V.atPair (e 1) (e 2) (e 0)) (by int16410)
  exact ⟨_,h _ _ u v _ s,s⟩

theorem union_graph (V : ZFCModel.{0}) (f g x y : V.obj) :
    V.atPair (V.sUnion (V.pair f g)) x y ↔ V.atPair f x y ∨ V.atPair g x y :=
  union_iff _ _ _ _

theorem Rule.add (h : Rule V H f) (k : Rule V H g) : Rule V H (V.sUnion (V.pair f g)) := by
  intro x y u v A t
  obtain ⟨B,b,r⟩ := rule_fiber h u v
  obtain ⟨S,s,l⟩ := rule_fiber k u v
  refine ZFCModel.trans (sub_bound ?_) (union_bound (omegaInf V) b s)
  intro z hz
  obtain ⟨m,e⟩ := (t _).mp hz
  exact (union_iff _ _ _ _).mpr (((union_graph _ _ _ _ _).mp e).imp
    (fun i => (r _).mpr ⟨m,i⟩) (fun i => (l _).mpr ⟨m,i⟩))

theorem Closed.parts (h : Closed V H (V.sUnion (V.pair f g)) A) :
    Closed V H f A ∧ Closed V H g A :=
  ⟨⟨h.1,fun _ _ _ b c d e => h.2 _ _ _ b c d ((union_graph _ _ _ _ _).mpr (.inl e))⟩,
    h.1,fun _ _ _ b c d e => h.2 _ _ _ b c d ((union_graph _ _ _ _ _).mpr (.inr e))⟩

theorem small_product (h : V.Product A A B) (m : Count V A) : Count V B := by
  obtain ⟨T,t⟩ := V.cartesian V.omega V.omega
  exact ZFCModel.trans (product_bound h t m m) (V.omega_square t)

theorem enlarge (h : Rule V H f) (sub : V.sub A H) (c : Count V A) :
    ∃ B, V.sub B H ∧ Count V B ∧ Step V H f A B := by
  obtain ⟨T,t⟩ := V.cartesian A A
  obtain ⟨U,u⟩ := V.cut H (push T (V.env f))
    (fun e => ∃ w, V.mem w (e 1) ∧ V.atPair (e 2) w (e 0)) (by int16410)
  change ∀ z, V.mem z U ↔ V.mem z H ∧ ∃ w, V.mem w T ∧ V.atPair f w z at u
  have count : Count V U := by
    refine cover_bound (r := f) (omegaInf V) (small_product t c) (fun _ n => ((u _).mp n).2) ?_
    intro i hi X b
    obtain ⟨x,y,hx,hy,rfl⟩ := (t _).mp hi
    apply h _ _ (sub _ hx) (sub _ hy)
    intro z
    rw [b]
    exact ⟨fun ⟨l,r⟩ => ⟨((u _).mp l).1,r⟩,fun ⟨l,r⟩ => ⟨(u _).mpr ⟨l,_,hi,r⟩,r⟩⟩
  refine ⟨_,?_,union_bound (omegaInf V) c count,fun _ n => (union_iff _ _ _ _).mpr (.inl n),?_⟩
  · intro z hz
    exact ((union_iff _ _ _ _).mp hz).elim (sub _) (fun a => ((u _).mp a).1)
  · intro x y z hx hy hz l
    exact (union_iff _ _ _ _).mpr (.inr ((u _).mpr
      ⟨hz,_,(t _).mpr ⟨_,_,hx,hy,rfl⟩,l⟩))

end IU13B2.Dyadic.Fragment
