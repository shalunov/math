import IU931Live
import IU931IndexedLimit

/-! Coherent column choices and the continuous indexed homomorphism. -/
namespace InvariantsUniversality.ProductsAndOrbit931.Indexed
open Set HKLTerminal HKLFusion MeasureTheory

universe u
variable {X : Type u}

theorem follow_path (d : Code X) (onto : range d.vertex = univ)
    (B : ℕ → ℕ → Set X) (pt : ∃ x, ∀ i, ∃ j, x ∈ B i j)
    (grow : ∀ (n : ℕ) (p : Global n) (f : ℕ → ℕ), live d (key d p f) B → linked d p f B) :
    ∃ (p : ∀ n, Global n) (f : ℕ → ℕ → ℕ), (∀ n, OneStep (p n) (p (n+1))) ∧
      (∀ n, agree d n (f n) (f (n+1))) ∧ ∀ n, live d (key d (p n) (f n)) B := by
  classical
  obtain ⟨x,hx⟩ := pt
  obtain ⟨z,rfl⟩ := show x ∈ range d.vertex from onto.symm ▸ mem_univ x
  let f₀ : ℕ → ℕ := fun _ => 0
  let l : Local (diag d f₀) 0 := ⟨fun _ => z, fun w => Empty.elim w, fun w => Empty.elim w⟩
  let A (n : ℕ) := {p : Global n × (ℕ → ℕ) // live d (key d p.1 p.2) B}
  have h₀ : Admissible l.toGlobal ⊤ (region d 0 f₀ B) l :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => trivial,fun _ =>
      ⟨hx,fun m hm => (Nat.not_lt_zero m hm).elim⟩⟩
  let u : A 0 := ⟨(l.toGlobal,f₀),original_live h₀⟩
  have next (n : ℕ) (p : A n) : ∃ q : A (n+1),
      OneStep p.val.1 q.val.1 ∧ agree d n p.val.2 q.val.2 := by
    obtain ⟨q,g,st,ag,h⟩ := grow n p.val.1 p.val.2 p.property
    exact ⟨⟨(q,g),h⟩,st,ag⟩
  choose step hs ha using next
  let path : ∀ n, A n := Nat.rec (motive := A) u step
  exact ⟨fun n => (path n).val.1,fun n => (path n).val.2,
    fun n => hs n (path n),fun n => ha n (path n),fun n => (path n).property⟩

theorem fixed_columns (d : Code X) (f : ℕ → ℕ → ℕ)
    (hf : ∀ n, agree d n (f n) (f (n+1))) (sur : Function.Surjective d.k) :
    ∃ g, ∀ n, agree d n (f n) g := by
  classical
  let t (i : ℕ) := Nat.find (sur i)
  let g (i : ℕ) := f (t i + 1) i
  have fixed (i n : ℕ) (h : t i < n) : f n i = g i := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have step := hf j (t i) hj
      rw [show d.k (t i) = i from Nat.find_spec (sur i)] at step
      exact step.symm.trans ih
  exact ⟨g,fun _ m hm => fixed _ _ ((Nat.find_min' (sur _) (rfl : d.k m = _)).trans_lt hm)⟩

theorem continuous_branch [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (d : Code X) (cv : Continuous d.vertex) (ce : ∀ i j, Continuous (d.edge i j))
    (onto : range d.vertex = univ) (sur : Function.Surjective d.k)
    (inc : ∀ i, Monotone (fun j => range (d.edge i j)))
    (nc : ¬ IndexColor (fun i j => range (d.edge i j))) :
    ∃ (g : ℕ → ℕ) (φ : JPCube.Cantor → X), Continuous φ ∧ ∀ (n : ℕ) (x y : JPCube.Cantor),
      (∀ j < n, x j = d.s n j) → x n = false → y n = true →
      (∀ j, j ≠ n → x j = y j) → (φ x,φ y) ∈ range (d.edge (d.k n) (g (d.k n))) := by
  obtain ⟨B,pt,grow⟩ := growing d cv ce inc nc
  obtain ⟨p,f,step,hf,hl⟩ := follow_path d onto B pt grow
  obtain ⟨g,ag⟩ := fixed_columns d f hf sur
  have configs (n : ℕ) : ∃ l : Local (diag d g) n, l.toGlobal = p n := by
    obtain ⟨l,ad⟩ := realize (hl n)
    refine ⟨reindex (ag n) l, ?_⟩
    have hv : l.toGlobal.vertex = (p n).vertex := funext fun v => funext (ad.vertexPrefix v)
    have hw : l.toGlobal.wire = (p n).wire := funext fun v => funext (ad.wirePrefix v)
    exact congrArg₂ Global.mk hv hw
  exact ⟨g,indexed_limit (diag d g) cv (fun _ => ce _ _) p step configs d.s (fun _ _ => rfl)⟩

end InvariantsUniversality.ProductsAndOrbit931.Indexed
