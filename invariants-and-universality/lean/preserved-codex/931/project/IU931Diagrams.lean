import LocalDichotomy
import JPCube

/-! Finite approximations for the indexed analytic graph dichotomy.
Only the columns at earlier births are fixed in an approximation. -/
namespace InvariantsUniversality.ProductsAndOrbit931.Indexed
open Set Function HKLTerminal HKLFusion HKLColoring

universe u

structure Code (X : Type u) where
  k : ℕ → ℕ
  s : ℕ → JPCube.Cantor
  vertex : Baire → X
  edge : ℕ → ℕ → Baire → X × X

variable {X : Type u}

def diag (d : Code X) (f : ℕ → ℕ) : Diagram X :=
  ⟨fun n _ => cut (d.s n) n, d.vertex, fun n => d.edge (d.k n) (f (d.k n))⟩

def region (d : Code X) (n : ℕ) (f : ℕ → ℕ) (B : ℕ → ℕ → Set X) : Set X :=
  {x | (∀ i, ∃ j, x ∈ B i j) ∧ ∀ m < n, x ∈ B (d.k m) (f (d.k m))}

abbrev Node := Σ n : ℕ, (Fin n → ℕ) × Global n

def key (d : Code X) {n : ℕ} (p : Global n) (f : ℕ → ℕ) : Node :=
  ⟨n,fun i => f (d.k i.val),p⟩

def live (d : Code X) (a : Node) (B : ℕ → ℕ → Set X) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i : Fin a.1, f (d.k i.val) = a.2.1 i) ∧
    ∃ l : Local (diag d f) a.1, Admissible a.2.2 ⊤ (region d a.1 f B) l

def agree (d : Code X) (n : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ m < n, f (d.k m) = g (d.k m)

theorem live_mono (d : Code X) (a : Node) (B C : ℕ → ℕ → Set X)
    (sub : B ≤ C) (h : live d a B) : live d a C := by
  obtain ⟨f, hf, l, hl⟩ := h
  refine ⟨f, hf, l, hl.vertexPrefix, hl.wirePrefix, hl.oneClass, ?_⟩
  intro v
  obtain ⟨all, old⟩ := hl.live v
  refine ⟨fun i => ?_, fun m hm => sub _ _ (old m hm)⟩
  obtain ⟨j,hj⟩ := all i
  exact ⟨j, sub i j hj⟩

theorem birth_before (n : ℕ) (w : Wire n) : birth n w < n := by
  induction n with
  | zero => exact Empty.elim w
  | succ n ih =>
    change Unit ⊕ (Wire n × Bool) at w
    rcases w with _ | ⟨w,i⟩
    · exact Nat.lt_succ_self n
    · exact Nat.lt_succ_of_lt (ih w)

theorem same_ports (d : Code X) (f g : ℕ → ℕ) (n : ℕ) (w : Wire n) :
    ports (diag d f) n w = ports (diag d g) n w := by
  induction n with
  | zero => exact Empty.elim w
  | succ n ih =>
    change Unit ⊕ (Wire n × Bool) at w
    rcases w with _ | ⟨w,i⟩
    · rfl
    · simp only [ports, ih w]

def reindex {d : Code X} {f g : ℕ → ℕ} {n : ℕ} (eq : agree d n f g)
    (l : Local (diag d f) n) : Local (diag d g) n where
  vertex := l.vertex
  wire := l.wire
  edge_eq := by
    intro w
    rw [← same_ports d f g]
    change d.edge _ (g (d.k (birth n w))) _ = _
    rw [← eq _ (birth_before n w)]
    exact l.edge_eq w

theorem realize {d : Code X} {f : ℕ → ℕ} {n : ℕ} {p : Global n} {B : ℕ → ℕ → Set X}
    (h : live d (key d p f) B) :
    ∃ l : Local (diag d f) n, Admissible p ⊤ (region d n f B) l := by
  obtain ⟨g, cg, l, hl⟩ := h
  have eq : agree d n g f := fun j hj => cg ⟨j,hj⟩
  refine ⟨reindex eq l, hl.vertexPrefix, hl.wirePrefix, hl.oneClass, ?_⟩
  intro v
  refine ⟨(hl.live v).1, ?_⟩
  intro j hj
  rw [← eq j hj]
  exact (hl.live v).2 j hj

theorem original_live {d : Code X} {f : ℕ → ℕ} {n : ℕ} {p : Global n} {B : ℕ → ℕ → Set X}
    {l : Local (diag d f) n} (h : Admissible p ⊤ (region d n f B) l) :
    live d (key d p f) B := ⟨f, fun _ => rfl, l, h⟩

end InvariantsUniversality.ProductsAndOrbit931.Indexed
