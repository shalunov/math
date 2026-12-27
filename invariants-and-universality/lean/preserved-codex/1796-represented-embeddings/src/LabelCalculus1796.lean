import Dedekind1796

/-! Label sequences and arbitrary generic tables for a rational presentation.
The output coefficients need only work on the traces of the ground alphabets.
No ground function is required to give the operations in the quotient. -/
noncomputable section
namespace IU1796
open Filter IU1794.Extension
universe u
variable {A B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}

abbrev Stream (A B : Type u) := ℕ → A → B
def Listed (G : Generic M B) (x : ℕ → Trace M A) : Prop :=
  ∃ f : Stream A B, Has M f ∧ ∀ n (a : Trace M A), G.holds (f n a.val) ↔ x n = a

def Binary (G : Generic M B) (op : Trace M A → Trace M A → Trace M A) : Prop :=
  ∃ f : A → A → A → B, Has M f ∧ ∀ a b c : Trace M A,
    G.holds (f a.val b.val c.val) ↔ op a b = c

def Action (G : Generic M B) (op : ℚ → Trace M A → Trace M A) : Prop :=
  ∃ f : ℚ → A → A → B, Has M f ∧ ∀ (r : ℚ) (a c : Trace M A),
    G.holds (f r a.val c.val) ↔ op r a = c

def Lengths (G : Generic M B) (len : Trace M A → ℝ) : Prop :=
  ∃ f : A → ℚ → B, Has M f ∧ ∀ (a : Trace M A) (q : ℚ),
    G.holds (f a.val q) ↔ (q : ℝ) < len a

def Rationals (G : Generic M B) (r : ℕ → ℚ) : Prop :=
  ∃ f : ℕ → ℚ → B, Has M f ∧ ∀ n q, G.holds (f n q) ↔ r n = q

theorem list_const (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ a : Trace M A, Listed G (fun _ => a) := by
  let z (a : A) : Stream A B := fun _ b => Ground (a = b) B
  have t (a b : A) := truth_ground (B := B) (a = b)
  unfold Truth at t
  filter_upwards [diagonalS fun a => (has (z a)).and (diagonalS (t a))] with M h G a
  obtain ⟨ha,e⟩ := h a.val a.property
  exact ⟨_,ha,fun _ b => (e b.val b.property G).trans Subtype.val_inj⟩

theorem list_reindex (A : Type u) (k : ℕ → ℕ) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ x : ℕ → Trace M A, Listed G x → Listed G (x ∘ k) := by
  filter_upwards [diagonalS fun f : Stream A B => has (f ∘ k)] with M h G x hx
  obtain ⟨f,hf,e⟩ := hx
  exact ⟨_,h f hf,fun n => e (k n)⟩

theorem list_binary (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ op : Trace M A → Trace M A → Trace M A, Binary G op →
      ∀ x y, Listed G x → Listed G y → Listed G (fun n => op (x n) (y n)) := by
  let z (f : A → A → A → B) (x y : Stream A B) : Stream A B :=
    fun n c => ⨆ a, ⨆ b, (x n a ⊓ y n b) ⊓ f a b c
  have t (f : A → A → A → B) (x y : Stream A B) (n : ℕ) (c : A) :=
    Truth.someS fun a => Truth.someS fun b =>
      ((Truth.atom (x n a)).and (Truth.atom (y n b))).and (Truth.atom (f a b c))
  unfold Truth at t
  filter_upwards [diagonalS fun f => diagonalS fun x => diagonalS fun y =>
    (has (z f x y)).and (countably fun n => diagonalS (t f x y n))] with M h G op ho u v hu hv
  obtain ⟨f,hf,e⟩ := ho
  obtain ⟨x,hx,ex⟩ := hu
  obtain ⟨y,hy,ey⟩ := hv
  obtain ⟨hz,k⟩ := h f hf x hx y hy
  refine ⟨_,hz,fun n c => (k n c.val c.property G).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,b,hb,⟨p,q⟩,r⟩
    dsimp only
    rw [(ex n ⟨a,ha⟩).mp p,(ey n ⟨b,hb⟩).mp q]
    exact (e _ _ _).mp r
  · intro p
    exact ⟨_,(u n).property,_,(v n).property,
      ⟨(ex n _).mpr rfl,(ey n _).mpr rfl⟩,(e _ _ _).mpr p⟩

theorem list_action (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ op : ℚ → Trace M A → Trace M A, Action G op →
      ∀ r x, Rationals G r → Listed G x → Listed G (fun n => op (r n) (x n)) := by
  let z (f : ℚ → A → A → B) (x : Stream A B) (y : ℕ → ℚ → B) : Stream A B :=
    fun n c => ⨆ a, ⨆ r, (x n a ⊓ y n r) ⊓ f r a c
  have t (f : ℚ → A → A → B) (x : Stream A B) (y : ℕ → ℚ → B) (n : ℕ) (c : A) :=
    Truth.someS fun a => someCount fun r =>
      ((Truth.atom (x n a)).and (Truth.atom (y n r))).and (Truth.atom (f r a c))
  unfold Truth at t
  filter_upwards [diagonalS fun f => diagonalS fun x => diagonalS fun y =>
    (has (z f x y)).and (countably fun n => diagonalS (t f x y n))] with M h G op ho r u hr hu
  obtain ⟨f,hf,e⟩ := ho
  obtain ⟨x,hx,ex⟩ := hu
  obtain ⟨y,hy,ey⟩ := hr
  obtain ⟨hz,k⟩ := h f hf x hx y hy
  refine ⟨_,hz,fun n c => (k n c.val c.property G).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,b,⟨p,q⟩,s⟩
    dsimp only
    rw [(ex n ⟨a,ha⟩).mp p,(ey n b).mp q]
    exact (e _ _ _).mp s
  · intro p
    exact ⟨_,(u n).property,r n,⟨(ex n _).mpr rfl,(ey n _).mpr rfl⟩,(e _ _ _).mpr p⟩

theorem list_length (A : Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ l : Trace M A → ℝ, Lengths G l →
      ∀ x, Listed G x → Coded G (fun n => l (x n)) := by
  let z (f : A → ℚ → B) (x : Stream A B) : Table B :=
    fun n q => ⨆ a, x n a ⊓ f a q
  have t (f : A → ℚ → B) (x : Stream A B) (n : ℕ) (q : ℚ) :=
    Truth.someS fun a => (Truth.atom (x n a)).and (Truth.atom (f a q))
  unfold Truth at t
  filter_upwards [diagonalS fun f => diagonalS fun x =>
    (has (z f x)).and (countably fun n => countably (t f x n))] with M h G l hl u hu
  obtain ⟨f,hf,e⟩ := hl
  obtain ⟨x,hx,ex⟩ := hu
  obtain ⟨hz,k⟩ := h f hf x hx
  refine ⟨_,hz,fun n q => (k n q G).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,p,r⟩
    dsimp only
    rw [(ex n ⟨a,ha⟩).mp p]
    exact (e _ _).mp r
  · intro p
    exact ⟨_,(u n).property,(ex n _).mpr rfl,(e _ _).mpr p⟩

end IU1796
