import IU322Infinite
import IU311OrdinalDock
import IU311OrdinaryWhole

/-! The ordinary reading on the public CE carriers. Each further
injection is used as an actual unary observation. -/
open Set Function IU321 IU311OrdinaryWhole IU311BooleanCells
open scoped Classical IU321
noncomputable section
namespace IU322

/-- The one-element list roster for the restriction of u to infinite sets. -/
def observations (u : Xh ↪ X) (hu : BorelLift u) (_ : Unit) :
    IU311Omit.ListObservation 1 where
  value p := forgetX (u (inclusion (p 0)))
  lift q := hu.choose (q 0)
  borel := hu.choose_spec.1.comp (measurable_pi_apply 0)
  computes := by
    intro q p h
    have e : denote (q 0) = inclusion (p 0) := Subtype.ext (h 0)
    exact (hu.choose_spec.2 (q 0)).trans (congrArg (fun a => (u a).1) e)

abbrev oneArity : Unit → ℕ := fun _ => 1

/-- The global intersection in the singleton roster agrees with the
support over all occurrences, even when the label never occurs. -/
theorem actual_core (u : Xh ↪ X) (hu : BorelLift u) (e : Xh ↪ X) :
    Core (m:=oneArity) (observations u hu) e =
      supportOf (e.trans (inclusion.trans u)) := by
  funext w
  ext r
  constructor
  · intro h x hx
    have k := h () (IU311UnaryBlocks.unaryTuple (n:=1) rfl x) hx
    rwa [IU311UnaryBlocks.unary_tupleUnion] at k
  · intro h j p hp
    exact Set.mem_iUnion.mpr ⟨0,h (p 0) hp⟩

/-- All the free pieces, shared-label equations and Boolean-cell
crossings below refer to a single application of the public theorem. -/
theorem same_bank (u : Xh ↪ X) (hu : BorelLift u) :
    ∃ e : Xh ↪ X, BorelLift e ∧ PreservesShapes e ∧
    (∃ b : Finset CE.C → Set CE.C,
      (∀ d, b d = labels (e.trans (inclusion.trans u)) d) ∧
      (∀ d, (b d).Countable ∧ (b d).Infinite) ∧
      (∀ d d' w, w ∈ b d → w ∈ b d' → d = d') ∧
      (∀ x w, w ∈ (u (inclusion (e x))).1 ↔
        ∃ d : Finset CE.C, (↑d : Set CE.C) ⊆ x.1 ∧ w ∈ b d)) ∧
    (∀ s t, (u (inclusion (e s))).1 ∩ (u (inclusion (e t))).1 =
      (u (inclusion (e (meetInput s t)))).1) ∧
    ∀ (r : ℕ) (forms : Fin r → UnaryKey oneArity) (A B : Finset (Fin r)),
      A ≠ B → ∀ s t, Disjoint
        (cellValue (m:=oneArity) (observations u hu) ⟨r,forms,A⟩ (e s)).1
        (cellValue (m:=oneArity) (observations u hu) ⟨r,forms,B⟩ (e t)).1 := by
  let H : ∀ i, IU311Omit.ListObservation (oneArity i) := observations u hu
  obtain ⟨e,_,bank⟩ := printed_3_1_1_ordinary (J:=Empty) (fun _ => 1)
    (fun _ => Unit) (fun _ => ()) (fun _ _ => ()) (fun j => j.elim)
    oneArity (fun _ => Nat.zero_lt_succ _) H
  let j : Unit ⊕ CellKey oneArity := .inl ()
  let v := e.trans (inclusion.trans u)
  let A : Xh → Set CE.C := fun x => (v x).1
  have law : UnaryLaw A (Core H e) := bank.unary j rfl
  let b := IU311OrdinaryWhole.block A (Core H e)
  have eq (d) : b d = labels v d := by
    change {w | (∃ x, w ∈ (v x).1) ∧ (↑d : Set CE.C) = Core (m:=oneArity) (observations u hu) e w} = _
    rw [actual_core]
    ext w
    exact and_congr Iff.rfl eq_comm
  refine ⟨e,bank.borel,bank.shapes,⟨b,eq,fun d =>
    ⟨law.countable d,law.every_infinite (varies v) d⟩,?_,?_⟩,?_,bank.cells_cross⟩
  · intro d d' w hx hy
    by_contra ne
    exact Set.disjoint_left.mp (law.disjoint ne) hx hy
  · intro x w
    change w ∈ A x ↔ _
    rw [law.pieces]
    simp only [Set.mem_iUnion,exists_prop]
    rfl
  · intro s t
    have k := bank.shared j j rfl rfl s t
    rw [Set.inter_self] at k
    exact k

theorem no_merge_countable (u : Xh ↪ X) (hu : BorelLift u) (r s : Rule) :
    ((∀ a b : Pairs Xh, output r (mapPair u a) = output r (mapPair u b) ↔
      output s (mapPair u a) = output s (mapPair u b)) → r = s) ∧
    ((∀ a b : Pairs Xh, output r (mapPair u a) = output r (mapPair u b) ↔
      unorderedKey s a = unorderedKey s b) → r = s) := by
  obtain ⟨e,_,he,⟨b,_,inf,dis,free⟩,_⟩ := same_bank u hu
  have k := no_collapse_of_blocks (inclusion.trans u) e he b
    (fun d => (inf d).2.nonempty) dis free r s
  refine ⟨fun h => k.1 ?_,fun h => k.2 ?_⟩
  · intro a c
    simpa only [pair_comp] using h (mapPair inclusion a) (mapPair inclusion c)
  · intro a c
    simpa only [pair_comp,output] using h (mapPair inclusion a) (mapPair inclusion c)

theorem no_merge_infinite (t : X ↪ X) (L : ENum → ENum) (m : Measurable L)
    (h : ∀ a (x : X), (denote a).1 = x.1 → (denote (L a)).1 = (t x).1)
    (r s : Rule) :
    ((∀ a b : Pairs X, output r (mapPair t a) = output r (mapPair t b) ↔
      output s (mapPair t a) = output s (mapPair t b)) → r = s) ∧
    ((∀ a b : Pairs X, output r (mapPair t a) = output r (mapPair t b) ↔
      output s a = output s b) → r = s) := by
  have k := no_merge_countable _ (padded_input t L m h).1 r s
  exact ⟨k.1 ∘ (padded_comparison t r s).1,k.2 ∘ (padded_comparison t r s).2⟩

theorem no_merge_parameters (t : Xh ↪ Xh) (L : ENum → ENum) (m : Measurable L)
    (h : ∀ a, denote (L a) = t (denote a)) (r s : Rule) :
    ((∀ a b : Pairs Xh, unorderedKey r (mapPair t a) = unorderedKey r (mapPair t b) ↔
      unorderedKey s (mapPair t a) = unorderedKey s (mapPair t b)) → r = s) ∧
    ((∀ a b : Pairs Xh, unorderedKey r (mapPair t a) = unorderedKey r (mapPair t b) ↔
      unorderedKey s a = unorderedKey s b) → r = s) := by
  obtain ⟨lift,k⟩ := parameter_comparison t L m h
  have z := no_merge_countable _ lift r s
  exact ⟨fun eq => z.1 fun a b => (k r a b).trans ((eq a b).trans (k s a b).symm),
    fun eq => z.2 fun a b => (k r a b).trans (eq a b)⟩

/-- Corollary 3.2.2 in the ordinary ZFC reading. The graph equality
of F is the only Borel requirement on F. No preservation or support
hypotheses are imposed on further Borel injections. -/
theorem printed_fifteen_rules_3_2_2_ZFC {Y : Type*} (F : Pairs X → Y)
    (hf : MixedBorel arity (fun _ p => F (pair p))) :
    Nat.card Rule = 15 ∧
    (∃ e : Xh ↪ X, BorelLift e ∧ PreservesShapes e ∧
      (∃! r : Rule, ∀ a b : Pairs Xh, F (mapPair e a) = F (mapPair e b) ↔
        unorderedKey r a = unorderedKey r b) ∧
      ∀ s : Rule, MixedBorel arity (fun _ p => output s (pair p)) ∧
        ∀ a b, output s (mapPair e a) = output s (mapPair e b) ↔
          unorderedKey s a = unorderedKey s b) ∧
    (∀ r s : Rule, (∀ a b : Pairs X, output r a = output r b ↔
      output s a = output s b) → r = s) ∧
    (∀ (t : X ↪ X) (L : ENum → ENum), Measurable L →
      (∀ a (x : X), (denote a).1 = x.1 → (denote (L a)).1 = (t x).1) →
      ∀ r s : Rule,
        ((∀ a b : Pairs X, output r (mapPair t a) = output r (mapPair t b) ↔
          output s (mapPair t a) = output s (mapPair t b)) → r = s) ∧
        ((∀ a b : Pairs X, output r (mapPair t a) = output r (mapPair t b) ↔
          output s a = output s b) → r = s)) ∧
    (∀ (u : Xh ↪ X), BorelLift u → ∀ r s : Rule,
        ((∀ a b : Pairs Xh, output r (mapPair u a) = output r (mapPair u b) ↔
          output s (mapPair u a) = output s (mapPair u b)) → r = s) ∧
        ((∀ a b : Pairs Xh, output r (mapPair u a) = output r (mapPair u b) ↔
          unorderedKey s a = unorderedKey s b) → r = s)) ∧
    ∀ (t : Xh ↪ Xh) (L : ENum → ENum), Measurable L →
      (∀ a, denote (L a) = t (denote a)) → ∀ r s : Rule,
        ((∀ a b : Pairs Xh, unorderedKey r (mapPair t a) = unorderedKey r (mapPair t b) ↔
          unorderedKey s (mapPair t a) = unorderedKey s (mapPair t b)) → r = s) ∧
        ((∀ a b : Pairs Xh, unorderedKey r (mapPair t a) = unorderedKey r (mapPair t b) ↔
          unorderedKey s a = unorderedKey s b) → r = s) := by
  have ord : IU321.OrdinalCopy.{0,0} := IU311OrdinalDock.ordinalCopy
  obtain ⟨e,l,p,h,n,k⟩ := ordinary_on_one_copy ord F hf
  exact ⟨n,⟨e,l,p,h,k⟩,all_occur.2.2.2.2.2,
    no_merge_infinite,no_merge_countable,no_merge_parameters⟩

end IU322
