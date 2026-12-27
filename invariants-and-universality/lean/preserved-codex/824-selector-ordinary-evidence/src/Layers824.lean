import Bad824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Layer
open Indexed Approx UnionCode
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- A countable conjunction of disjunctions of simultaneous positive
and negative requirements on a truth vector. -/
def cover (T P B : Wire M) (A : O M → Prop) :=
  ∀ i, ∃ w, T i w ∧ requiresAt P B A w

def layers (D F : System M) (T P B : Wire M) :=
  (∀ a i, Holds M F.gates (pair h a i) ↔
    (a = zero h ∧ Holds M D.gates i) ∨ a = one h ∨ a = two h ∨ a = three h) ∧
  (∀ a i b j, Arc M F.edges (pair h a i) (pair h b j) ↔
    (a = zero h ∧ b = zero h ∧ Arc M D.edges i j) ∨
    (a = one h ∧ b = zero h ∧ i = j) ∨
    (a = two h ∧ b = one h ∧ P i j) ∨
    (a = two h ∧ b = zero h ∧ B i j) ∨
    (a = three h ∧ b = two h ∧ T i j)) ∧
  (∀ a i b j, Arc M F.equal (pair h a i) (pair h b j) ↔
    a = zero h ∧ b = zero h ∧ Arc M D.equal i j) ∧
  (∀ a i, Holds M F.yes (pair h a i) ↔ a = zero h ∧ Holds M D.yes i) ∧
  (∀ a i, Holds M F.no (pair h a i) ↔ (a = zero h ∧ Holds M D.no i) ∨ a = three h)

def block (a : O M) (P : O M → Prop) := fun i => ∃ k, i = pair h a k ∧ P k
theorem block_iff (a b i : O M) (P : O M → Prop) : block h a P (pair h b i) ↔ b = a ∧ P i := by
  constructor
  · rintro ⟨k,e,t⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e
    exact ⟨rfl,t⟩
  · rintro ⟨rfl,v⟩
    exact ⟨i,rfl,v⟩

include h in
theorem read_set (A : M.obj) : SetIn M (Holds M A) :=
  set_by h _ (.mem 0 1) (fun _ => A) (fun _ => Iff.rfl)

theorem build (D : System M) {T P B : Wire M}
    (t : RelIn M T) (p : RelIn M P) (b : RelIn M B) :
    ∃ F, layers h D F T P B := by
  have all : SetIn M (fun _ => True) := ⟨M.omega,fun _ a => a,fun i =>
    iff_of_true i.property trivial⟩
  obtain ⟨G,_,g⟩ := bothSet h (Bad.tagSet h (zero h) (read_set h D.gates))
    (bothSet h (Bad.tagSet h (one h) all)
      (bothSet h (Bad.tagSet h (two h) all) (Bad.tagSet h (three h) all)))
  obtain ⟨E,e⟩ := union h (tagged h (zero h) (zero h) (raw D.edges))
    (union h (tagged h (one h) (zero h) (diag h))
    (union h (tagged h (two h) (one h) p)
    (union h (tagged h (two h) (zero h) b) (tagged h (three h) (two h) t))))
  obtain ⟨L,l⟩ := tagged h (zero h) (zero h) (raw D.equal)
  obtain ⟨Y,_,y⟩ := Bad.tagSet h (zero h) (read_set h D.yes)
  obtain ⟨N,_,n⟩ := bothSet h (Bad.tagSet h (zero h) (read_set h D.no))
    (Bad.tagSet h (three h) all)
  refine ⟨⟨G,E,L,Y,N⟩,fun a i => (g _).trans ?_,fun a i c j => (e _ _).trans ?_,
    fun a i c j => (l _ _).trans (lift_iff h),fun a i => (y _).trans (block_iff h _ _ _ _),
    fun a i => (n _).trans ?_⟩
  · simp only [pair_eq,and_true]
    grind
  · exact or_congr (lift_iff h) (or_congr (lift_iff h) (or_congr (lift_iff h)
      (or_congr (lift_iff h) (lift_iff h))))
  · simp only [pair_eq]
    grind
end Brief824.Layer
