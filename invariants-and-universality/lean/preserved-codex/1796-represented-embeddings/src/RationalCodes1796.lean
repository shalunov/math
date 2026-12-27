import SameGeneric1796

/-! The actual internal power graph indexes all rational diagrams.
The three sections of a code give addition, rational multiplication and
all strict rational comparisons with the norm. -/
noncomputable section
namespace IU1796.Diagram
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1794 IU1794.Extension
universe u v
variable {κ θ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {M : Hull.{u}} {G : Generic M B} {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]
abbrev R := ULift.{u} ℚ
abbrev Alphabet (A : Type u) := (A × A × A) ⊕ (R.{u} × A × A) ⊕ (A × R.{u})

def address (h : ℵ₀ ≤ κ) : Alphabet (Color κ) ↪ Color κ := by
  have r : #R.{u} ≤ κ := mk_le_aleph0.trans h
  have k : #(Color κ) ≤ κ := (mk_ord_toType _).le
  apply Classical.choice
  apply (Cardinal.le_def _ _).mp
  rw [mk_ord_toType]
  simp only [Alphabet,mk_sum,mk_prod,lift_id]
  exact add_le_of_le h (mul_le_of_le h k (mul_le_of_le h k k))
    (add_le_of_le h (mul_le_of_le h r (mul_le_of_le h k k)) (mul_le_of_le h k r))

def matrix (h : ℵ₀ ≤ κ) (a : Color κ → Color κ → Color κ → B)
    (b : ℚ → Color κ → Color κ → B) (c : Color κ → ℚ → B) : Name B :=
  Power.bits (κ := κ) (Function.extend (address h)
    (Sum.elim (fun t => a t.1 t.2.1 t.2.2)
      (Sum.elim (fun t => b t.1.down t.2.1 t.2.2) (fun t => c t.1 t.2.down))) (fun _ => ⊥))

def Describes (h : ℵ₀ ≤ κ) (x : Name B) (P : IU1796.Presentation G (Color κ) D) : Prop :=
  (∀ i j k : Trace M (Color κ),
    In G (checked B (address h (.inl (i.val,j.val,k.val)))) x ↔ P.plus i j = k) ∧
  (∀ (r : ℚ) (i k : Trace M (Color κ)),
    In G (checked B (address h (.inr (.inl (⟨r⟩,i.val,k.val))))) x ↔ P.scale r i = k) ∧
  ∀ (i : Trace M (Color κ)) (r : ℚ),
    In G (checked B (address h (.inr (.inr (i.val,⟨r⟩))))) x ↔ (r : ℝ) < ‖P.d i‖

lemma read_matrix (h : ℵ₀ ≤ κ) (a : Color κ → Color κ → Color κ → B)
    (b : ℚ → Color κ → Color κ → B) (c : Color κ → ℚ → B) (t : Alphabet (Color κ)) :
    mem (checked B (address h t)) (matrix h a b c) =
      Sum.elim (fun t => a t.1 t.2.1 t.2.2)
        (Sum.elim (fun t => b t.1.down t.2.1 t.2.2) (fun t => c t.1 t.2.down)) t := by
  rw [matrix,Power.mem_bits,(address h).injective.extend_apply]

theorem represent (h : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B,
    ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
      (P : IU1796.Presentation G (Color κ) D),
    ∃ x : Name B, Own M x ∧ In G x (Power.name B κ) ∧ Describes h x P := by
  filter_upwards [diagonalS fun a => diagonalS fun b => diagonalS fun c =>
    own (matrix (B := B) h a b c)] with M m G D _ _ P
  obtain ⟨a,ha,ea⟩ := P.add_code
  obtain ⟨b,hb,eb⟩ := P.smul_code
  obtain ⟨c,hc,ec⟩ := P.norm_code
  refine ⟨_,m _ ha _ hb _ hc,?_,?_,?_,?_⟩
  · unfold In matrix
    rw [Power.mem_name,Power.bits_sub]
    exact G.top
  · intro i j k
    unfold In
    rw [read_matrix]
    exact ea i j k
  · intro r i k
    unfold In
    rw [read_matrix]
    exact eb r i k
  · intro i r
    unfold In
    rw [read_matrix]
    exact ec i r

def Numbered (h : ℵ₀ ≤ κ) (G : Generic M B) (L : Name B) (i : Color (2 ^ κ))
    (P : IU1796.Presentation G (Color κ) D) : Prop :=
  Has M i ∧ ∃ x, Link G (Power.name B κ) L i x ∧ Describes h x P

theorem number (h : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Conclusion G κ θ →
    ∃ L, Own M L ∧
      (∀ i : Color (2 ^ κ), Has M i → ∃ x, Link G (Power.name B κ) L i x) ∧
      (∀ i : Color (2 ^ κ), Has M i → ∀ x y, Link G (Power.name B κ) L i x →
        Link G (Power.name B κ) L i y → Same G x y) ∧
      ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        (P : IU1796.Presentation G (Color κ) D), ∃ i, Numbered h G L i P := by
  filter_upwards [represent.{u,v} (B := B) h] with M r G c
  obtain ⟨L,hl,slots,fn,_,onto⟩ := c.powerGraph
  refine ⟨L,hl,slots,fn,?_⟩
  intro D _ _ P
  obtain ⟨x,hx,k,e⟩ := r G D P
  obtain ⟨i,hi,t⟩ := onto _ hx k
  exact ⟨i,hi,x,t,e⟩

end IU1796.Diagram
