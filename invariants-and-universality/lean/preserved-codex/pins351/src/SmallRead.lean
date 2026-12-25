import Share
import Trace
import Jump

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x y

variable {P : Type u} [Preorder P] {κ : Cardinal.{u}}
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}

/-- For each coordinate and starting condition, prescribe at most κ many
extensions at each point. Keeping them in M suffices for that coordinate
to match some coordinate on P below a refinement in M. -/
theorem coordinate_rule (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (hk : ℵ₀ ≤ κ) (bound : Supports κ F)
    {t : Path P → ℕ → X} (ht : Name t)
    (h : ∀ᶠ a in gen (P × P), Incl F (t a.fst) (t a.snd))
    (p : P) (n : ℕ) :
    ∃ f : P → Set P, (∀ i, #(f i) ≤ κ) ∧
      ∀ (M : Set P) (hp : p ∈ M), (∀ i ∈ M, f i ⊆ M) →
        ∀ (r : P) (g : Path (M × P) → Prop), (∀ᶠ a in gen (M × P), g a) →
        ∃ a : Path (M × P), a.Thru (⟨p,hp⟩,r) ∧ g a ∧ ∃ j, F.r (t a.fst.up n) (t a.snd j) := by
  obtain ⟨q,le,Q,ord,ne,card,s,hs,w⟩ := representative_below mF bound t ht h p n
  have occursQ := occurs mF ht hs h n q w
  obtain ⟨d,sz,trace⟩ := product_trace hk card w
  refine ⟨fun i => {q} ∪ d i,fun i => ?_,?_⟩
  · refine (mk_union_le _ _).trans ((add_le_add ?_ (sz i)).trans_eq (add_eq_self hk))
    rw [mk_singleton]
    exact one_le_aleph0.trans hk
  intro M hp cl r g hg
  let qm : M := ⟨q,cl p hp (Or.inl rfl)⟩
  have hw := trace M (fun i hi _ hx => cl i hi (Or.inr hx))
  obtain ⟨a,ha,ga,ma⟩ := share t s n qm r hw occursQ g hg
  exact ⟨a,ha.weaken ⟨le,le_rfl⟩,ga,ma⟩

variable {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Close a small suborder simultaneously under the name's Borel
generators and all local comparison rules. This avoids choosing an
enumeration of the quotient of virtual constituents. -/
theorem small_inclusion [Nonempty P] (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (hk : ℵ₀ ≤ κ) (bound : Supports κ F)
    {t : Path P → Y} (ht : Name t) {f : Y → ℕ → X} (mf : Measurable f)
    (h : ∀ᶠ a in gen (P × P), Incl F (f (t a.fst)) (f (t a.snd))) :
    ∃ M : Set P, M.Nonempty ∧ #M ≤ κ ∧ Name (fun a : Path M => t a.up) ∧
      ∀ᶠ a in gen (M × P), Incl F (f (t a.fst.up)) (f (t a.snd)) := by
  obtain ⟨d,sd,td⟩ := ht.trace
  choose W sw tw using coordinate_rule mF hk bound (ht.comp mf) h
  let bank (p i : P) := d i ∪ ⋃ n, W p n i
  have size (p i : P) : #(bank p i) ≤ κ := by
    have h₁ := (le_aleph0_iff_set_countable.mpr (sd i)).trans hk
    have h₂ := small_union hk (fun n => W p n i) (by simpa using hk) (fun n => sw p n i)
    exact (mk_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_eq_self hk))
  obtain ⟨M,ne,sz,cl⟩ := close_small κ hk bank size
  have ht' := td M (fun i hi _ hx => cl i hi i hi (Or.inl hx))
  refine ⟨M,ne,sz,ht',eventually_countable_forall.mpr ?_⟩
  intro n
  have test (j : ℕ) : Nice (fun a : Path (M × P) => F.r (f (t a.fst.up) n) (f (t a.snd) j)) :=
    (((ht'.comp mf).comp (measurable_pi_apply n)).prod
      ((ht.comp mf).comp (measurable_pi_apply j))) _ mF
  refine Nice.force (Nice.ex (f := fun a : Path (M × P) => fun j =>
    F.r (f (t a.fst.up) n) (f (t a.snd) j)) test) ?_
  rintro ⟨⟨p,hp⟩,r⟩ g hg
  exact tw p n M hp (fun i hi _ hx => cl p hp i hi (Or.inr (mem_iUnion.mpr ⟨n,hx⟩))) r g hg

end
end Pins
#print axioms Pins.coordinate_rule
#print axioms Pins.small_inclusion
