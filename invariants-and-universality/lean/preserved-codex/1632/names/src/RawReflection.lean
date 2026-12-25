import RawEmbeddings

/-! The raw attachment to §16.3.2. All quotient and model theory
arguments below are applications of the frozen presentation package. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p q : B}
  {κ : Cardinal.{u}} {S : Components L B}

def Preserves (S : Components L B) (q : B) (N : Type u) [L.Structure N]
    (v : Index B K → Name B) (g : Index B K → N) : Prop :=
  (∀ φ : L.Sentence, q ≤ S.sentence φ → N ⊨ φ) ∧
  (∀ (M : Type u) [L.Structure M] (E : Name B), q ≤ S.embedding M E →
    ∃ (e : M → Index B K) (f : M ↪[L] N), (∀ x, f x = g (e x)) ∧
      ∀ x y, q ⊓ S.edge E x y ≤ beq y (v (e x))) ∧
  (∀ (M : Type u) [L.Structure M] (E : Name B), q ≤ S.elementary M E →
    ∃ (e : M → Index B K) (f : M ↪ₑ[L] N), (∀ x, f x = g (e x)) ∧
      ∀ x y, q ⊓ S.edge E x y ≤ beq y (v (e x)))

theorem Attachment.preserves [Nonempty K] (T : Attachment S p K)
    (hq : q ≤ p) {N : Type u} [L.Structure N] (g : Index B K → N)
    (h : T.presentation.Reflects q N g) : Preserves S q N T.D.realize g := by
  refine ⟨fun φ hφ => h.1 φ ((cuts (T.sentence_match φ) hq).mp hφ), ?_, ?_⟩
  · intro M s E he
    obtain ⟨e, hx, hy⟩ := T.liftEmbedding hq M E he
    obtain ⟨f, hf⟩ := h.2.1 M e hy
    exact ⟨e, f, hf, hx⟩
  · intro M s E he
    obtain ⟨e, hx, hy⟩ := T.liftElementary hq M E he
    obtain ⟨f, hf⟩ := h.2.2 M e hy
    exact ⟨e, f, hf, hx⟩

/-- All three ground atomic tests use the same classes and the actual
raw equality, relation sets and function graphs. -/
def Atomic (S : Components L B) (U : Ultra B) (N : Type u) [L.Structure N]
    (v : Index B K → Name B) (g : Index B K → N) : Prop :=
  (∀ x y, g x = g y ↔ U.holds (beq (v x) (v y))) ∧
  (∀ {n} (r : L.Relations n) x, Structure.RelMap r (g ∘ x) ↔ U.holds (S.rel r (v ∘ x))) ∧
  (∀ {n} (f : L.Functions n) x y, Structure.funMap f (g ∘ x) = g y ↔
    U.holds (S.graph f (v ∘ x) (v y)))

/-- The original single host is a single raw well-founded name s.
The repeated enumeration, nonempty extension, reflected ground model
and all maps are outputs. -/
theorem single {s : Name B} (hκ : ℵ₀ ≤ κ)
    (hs : p ≤ hostValue L κ s)
    (hu : ∃ U : Ultra B, U.holds p ∧ SmallQuotient κ.ord.ToType U) :
    ∃ (D : Roster (decode L s).A p κ.ord.ToType) (N : Type u) (_ : L.Structure N)
      (U : Ultra B) (g : Index B κ.ord.ToType → N),
      p ≤ beq D.expanded (decode L s).A ∧ (⨆ x, mem x D.expanded) = ⊤ ∧
      U.holds p ∧ SmallQuotient κ.ord.ToType U ∧ Nonempty N ∧ #N ≤ κ ∧
      Function.Surjective g ∧ Atomic (decode L s) U N D.realize g ∧
      Preserves (decode L s) p N D.realize g := by
  have hinf : Infinite κ.ord.ToType := infinite_iff.mpr (hκ.trans_eq (mk_ord_toType κ).symm)
  have hp : ⊥ < p := by
    obtain ⟨U,h,_⟩ := hu
    exact bot_lt_iff_ne_bot.mpr (fun e => U.bot (e ▸ h))
  obtain ⟨T⟩ := attach hp hs
  obtain ⟨_,N,sN,U,g,hpU,hk,hn,hN,hg,he,hr,hf,href⟩ := graphReflection T.tables
    T.tables_small hu
  exact ⟨T.D,N,sN,U,g,T.D.expanded_eq,T.D.expanded_nonempty,hpU,hk,hn,
    hN.trans_eq (mk_ord_toType κ),hg,⟨he,hr,hf⟩,T.preserves le_rfl g href⟩

end IU1632.Raw

#print axioms IU1632.Raw.Attachment.preserves
#print axioms IU1632.Raw.single
