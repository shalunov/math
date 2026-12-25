import Coding

/-! Atomic labels for the rooted trees of §3.6.1. -/
namespace SingleRows
open FirstOrder
variable {L : Language.{0,0}}

/-- A finite sequence of positions, with repetitions allowed, followed by
an equality atom or a relation atom in the selected variables. -/
abbrev Test (L : Language.{0,0}) := Σ k : ℕ, (Fin k → ℕ) ×
  ((L.Term (Fin k) × L.Term (Fin k)) ⊕ Σ n : ℕ, L.Relations n × (Fin n → L.Term (Fin k)))

theorem test_countable [∀ k, Countable (L.Functions k)] [∀ k, Countable (L.Relations k)] :
    Countable (Test L) := by infer_instance

def selectAt (u : List ℕ) {k : ℕ} (p : Fin k → ℕ) (i : Fin k) := u[p i]?.getD 0

/-- A test with an out-of-range index is false on this tuple. -/
def label (M : L.Structure ℕ) (u : List ℕ) : Test L → Prop
  | ⟨_, p, .inl (t,w)⟩ => (∀ i, p i < u.length) ∧
      eval M (selectAt u p) t = eval M (selectAt u p) w
  | ⟨_, p, .inr ⟨_,r,t⟩⟩ => (∀ i, p i < u.length) ∧
      rel M r (eval M (selectAt u p) ∘ t)

theorem label_iff (M N : L.Structure ℕ) (s : Node) :
    Atomic M N s ↔ ∀ j, label M (s.map Prod.fst) j ↔ label N (s.map Prod.snd) j := by
  constructor
  · rintro h ⟨k,p,a⟩
    have atom (hp : ∀ i, p i < s.length) :=
      h k (selectAt (s.map Prod.fst) p) (selectAt (s.map Prod.snd) p) fun i => by
        simp [selectAt, List.getElem?_eq_getElem (hp i)]
    rcases a with ⟨t,w⟩ | ⟨n,r,t⟩
    · simp only [label, List.length_map]
      exact and_congr_right fun hp => (atom hp).1 t w
    · simp only [label, List.length_map]
      exact and_congr_right fun hp => (atom hp).2 n r t
  · intro h k u v m
    choose p hp he using fun i => List.mem_iff_getElem.mp (m i)
    have hu : selectAt (s.map Prod.fst) p = u := by
      funext i
      simp [selectAt, List.getElem?_eq_getElem (hp i), he i]
    have hv : selectAt (s.map Prod.snd) p = v := by
      funext i
      simp [selectAt, List.getElem?_eq_getElem (hp i), he i]
    constructor
    · intro t w
      simpa only [label, List.length_map, and_iff_right hp, hu, hv] using
        h ⟨k,p,.inl (t,w)⟩
    · intro n r t
      simpa only [label, List.length_map, and_iff_right hp, hu, hv] using
        h ⟨k,p,.inr ⟨n,r,t⟩⟩

theorem label_borel {X : Type*} [MeasurableSpace X] {M : X → L.Structure ℕ}
    (m : Reading M) (u : List ℕ) (j : Test L) : MeasurableSet {x | label (M x) u j} := by
  rcases j with ⟨k,p,⟨t,w⟩ | ⟨n,r,t⟩⟩
  · exact (Measurable.and measurable_const
      ((m.term (selectAt u p) t).eq (m.term (selectAt u p) w))).setOf
  · exact (Measurable.and measurable_const (m.relation (selectAt u p) r t)).setOf

end SingleRows
