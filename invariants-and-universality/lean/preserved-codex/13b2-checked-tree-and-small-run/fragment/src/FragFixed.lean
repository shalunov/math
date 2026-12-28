import FragCollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

namespace Collapse
variable {l : List Formula} (d : Collapse V H A T f l)
include d

theorem fixed (m : V.mem x A) (c : Count V x)
    (w : ∀ i, V.mem i x → V.mem i A → V.app f i = i) : V.app f x = x := by
  apply V.laws.ext
  intro j
  rw [d.graph.image m]
  constructor
  · rintro ⟨i,u,v,rfl⟩
    exact (w _ v u).symm ▸ v
  intro v
  have u := d.hull.elements _ m c _ v
  exact ⟨_,u,v,w _ v u⟩

theorem digit (a : V.mem x V.omega) : V.app f x = x := by
  obtain ⟨B,t⟩ := V.cut V.omega (V.env f)
    (fun s => ¬ V.atPair (s 1) (s 0) (s 0)) (by int16410)
  have row (i) (m : V.mem i V.omega) : V.atPair f i (V.app f i) :=
    (d.maps.1.2 _ (d.hull.digits _ m)).2
  by_contra ne
  obtain ⟨i,r,s⟩ := V.laws.foundation _
    (nonempty_set ((t x).mpr ⟨a,fun h => ne (map_at d.maps.1 h)⟩))
  obtain ⟨m,n⟩ := (t i).mp r
  have b := V.omega_ord.1 i m
  have e := d.fixed (d.hull.digits _ m) (sub_bound b) (by
    intro j u _
    apply map_at d.maps.1
    exact Classical.byContradiction fun h => s _ u ((t j).mpr ⟨b j u,h⟩))
  have q := row i m
  rw [e] at q
  exact n q

theorem omega : V.app f V.omega = V.omega :=
  d.fixed d.hull.nat (V.refl_bound _) fun _ a _ => d.digit a

theorem real (a : V.mem x (C V)) (m : V.mem x A) : V.app f x = x :=
  d.fixed m (sub_bound ((V.laws.power_spec _ _).mp a)) fun _ b _ =>
    d.digit (((V.laws.power_spec _ _).mp a) _ b)

theorem pair_members (m : V.mem (V.pair x y) A) : V.mem x A ∧ V.mem y A := by
  have h := d.hull.elements _ m (Cross.pair_count V x y)
  exact ⟨h _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),h _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem pair (m : V.mem (V.pair x y) A) :
    V.app f (V.pair x y) = V.pair (V.app f x) (V.app f y) := by
  obtain ⟨a,b⟩ := d.pair_members m
  apply V.laws.ext
  intro z
  rw [d.graph.image m,V.laws.pair_spec]
  constructor
  · rintro ⟨i,_,w,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp w with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨_,a,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
  exact ⟨_,b,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem unpack (m : V.mem (V.ordered x y) A) : V.mem x A ∧ V.mem y A :=
  d.pair_members (d.pair_members m).2

theorem ordered (m : V.mem (V.ordered x y) A) :
    V.app f (V.ordered x y) = V.ordered (V.app f x) (V.app f y) := by
  obtain ⟨a,b⟩ := d.pair_members m
  exact (d.pair m).trans (congrArg₂ V.pair (d.pair a) (d.pair b))

theorem graph_entry (m : V.mem g A) (a : V.mem x A) (b : V.mem y A) :
    V.atPair (V.app f g) (V.app f x) (V.app f y) ↔ V.atPair g x y := by
  have z := d.hull.pairs x y a b
  exact (d.ordered z ▸ d.reflects z m : V.mem (V.ordered (V.app f x) (V.app f y)) (V.app f g) ↔ _)
end Collapse

end IU13B2.Dyadic.Fragment
