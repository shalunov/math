module
public import IU157Converse
public import IU157Companion

/-!
A color now records which atomic truth assignments are attainable by a
tuple of witnesses. The original quotient calculation works on the larger
tuples once we fill the missing corner separately for each witness.
-/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive
variable {L : Language.{u,u}} {α β : Type} {M B : Type u}

/-- An existential presentation of a formula in all models of the companion. -/
structure Presentation (S : L.Theory) (φ : L.Formula α) where
  k : ℕ
  q : L.Formula (α ⊕ Fin k)
  qf : q.IsQF
  spec : ∀ (N : IUModel S) (x : α → N),
    φ.Realize x ↔ ∃ w : Fin k → N, q.Realize (Sum.elim x w)
  atoms : Equations L (α ⊕ Fin k)
  reads : Reads atoms q

/-- The finite collection of attainable colors of the extended tuple. -/
def profile [L.Structure M] (E : Equations L (α ⊕ β)) (x : α → M) :
    Set (E → Prop) := {c | ∃ w : β → M, color E (Sum.elim x w) = c}

namespace Mixer
variable [L.Structure M] [L.Structure (B × B)] (m : Mixer L M B)
    (E : Equations L (α ⊕ β))

/-- The three good corners have the same profile as the reference tuple. -/
def Auxiliary (p x : α → M) : Prop :=
  ∃ y z t : α → M, profile E p = profile E y ∧ profile E p = profile E z ∧
    profile E p = profile E t ∧ ∀ i, m.R (x i) (y i) (z i) (t i)

/-- A sample either has three matching profiles, or has one repeated
exception. The exceptional tuple is the missing corner of a rectangle. -/
def Sample (p x y z : α → M) : Prop :=
  (profile E p = profile E x ∧ profile E p = profile E y ∧ profile E p = profile E z) ∨
  (x = z ∧ y = p ∧ m.Auxiliary E p x) ∨ (y = z ∧ x = p ∧ m.Auxiliary E p y)

variable {m E} {p x y z a b c : α → M}

private theorem match_witness (w : β → M) (e : profile E p = profile E x) :
    ∃ v : β → M, color E (Sum.elim p w) = color E (Sum.elim x v) := by
  have h : color E (Sum.elim p w) ∈ profile E x := e ▸ ⟨w,rfl⟩
  exact ⟨h.choose,h.choose_spec.symm⟩

private theorem fill_witness (fill : ∀ y z t : M, ∃ v, m.R v y z t)
    (w : β → M) (h : m.Auxiliary E p x) :
    ∃ v : β → M, m.Corner E (Sum.elim p w) (Sum.elim x v) := by
  obtain ⟨y,z,t,ey,ez,et,hr⟩ := h
  obtain ⟨wy,hy⟩ := match_witness w ey
  obtain ⟨wz,hz⟩ := match_witness w ez
  obtain ⟨wt,ht⟩ := match_witness w et
  let v (i : β) := (fill (wy i) (wz i) (wt i)).choose
  refine ⟨v,Sum.elim y wy,Sum.elim z wz,Sum.elim t wt,hy,hz,ht,?_⟩
  rintro (i|i)
  · exact hr i
  · exact (fill (wy i) (wz i) (wt i)).choose_spec

/-- Extend a sample. When it is the detecting factor, choose the same
witness twice so that the separation implication continues to hold. -/
private theorem sample_witness (fill : ∀ y z t : M, ∃ v, m.R v y z t)
    (w : β → M) (h : m.Sample E p x y z) :
    ∃ u v t : β → M,
      m.Good E (Sum.elim p w) (Sum.elim x u) (Sum.elim y v) (Sum.elim z t) ∧
      (ReadsBack p x y z →
        ReadsBack (Sum.elim p w) (Sum.elim x u) (Sum.elim y v) (Sum.elim z t)) := by
  rcases h with ⟨ex,ey,ez⟩ | ⟨rfl,rfl,hx⟩ | ⟨rfl,rfl,hy⟩
  · by_cases back : ReadsBack p x y z
    · rcases back with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨u,hu⟩ := match_witness w ex
        exact ⟨u,w,u,.inl ⟨hu,rfl,hu⟩,fun _ => .inl ⟨rfl,rfl⟩⟩
      · obtain ⟨v,hv⟩ := match_witness w ey
        exact ⟨w,v,v,.inl ⟨rfl,hv,hv⟩,fun _ => .inr ⟨rfl,rfl⟩⟩
    obtain ⟨u,hu⟩ := match_witness w ex
    obtain ⟨v,hv⟩ := match_witness w ey
    obtain ⟨t,ht⟩ := match_witness w ez
    exact ⟨u,v,t,.inl ⟨hu,hv,ht⟩,fun h' => (back h').elim⟩
  · obtain ⟨u,hu⟩ := fill_witness fill w hx
    exact ⟨u,w,u,.inr (.inl ⟨rfl,rfl,hu⟩),fun _ => .inl ⟨rfl,rfl⟩⟩
  · obtain ⟨v,hv⟩ := fill_witness fill w hy
    exact ⟨w,v,v,.inr (.inr ⟨rfl,rfl,hv⟩),fun _ => .inr ⟨rfl,rfl⟩⟩

theorem join_profile (fill : ∀ y z t : M, ∃ v, m.R v y z t)
    (h : m.Sample E p x y z) (k : m.Sample E p a b c)
    (back : ReadsBack p x y z ∨ ReadsBack p a b c) :
    profile E p ⊆ profile E (m.join x y z a b c) := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨u,v,t,hg,hb⟩ := sample_witness fill w h
  obtain ⟨u',v',t',kg,kb⟩ := sample_witness fill w k
  have e := m.join_color hg kg (back.imp hb kb)
  refine ⟨m.join u v t u' v' t',?_⟩
  refine Eq.trans (congrArg (color E) ?_) e.symm
  funext i
  cases i <;> rfl

/-- The intermediate quotient only has to model the base theory. Pass
its witnesses along the embedding before using the existential equivalence. -/
theorem lift_test {S : L.Theory} {φ : L.Formula α} (D : Presentation S φ)
    (hM : M ⊨ S) [Nonempty M] {N : IUModel S} (e : (B × B) ↪[L] N)
    (fill : ∀ y z t : M, ∃ v, m.R v y z t)
    (h : m.Sample D.atoms p x y z) (k : m.Sample D.atoms p a b c)
    (back : ReadsBack p x y z ∨ ReadsBack p a b c) (hp : φ.Realize p) :
    φ.Realize (e ∘ m.join x y z a b c) := by
  obtain ⟨w,hw⟩ := (D.spec hM.bundled p).mp hp
  obtain ⟨v,hv⟩ := join_profile fill h k back
    (show color D.atoms (Sum.elim p w) ∈ profile D.atoms p from ⟨w,rfl⟩)
  have hv' := (D.reads hv).mpr hw
  have hq := (D.qf.realize_embedding e (v := Sum.elim (m.join x y z a b c) v)
    (xs := default)).mpr hv'
  rw [Subsingleton.elim (e ∘ (default : Fin 0 → B × B)) default] at hq
  refine (D.spec N _).mpr ⟨e ∘ v,?_⟩
  rw [← Sum.comp_elim]
  exact hq

end Mixer
#print axioms Mixer.join_profile
#print axioms Mixer.lift_test
end IU.Root.Ch17.JointGroups.Boundary.Olive
