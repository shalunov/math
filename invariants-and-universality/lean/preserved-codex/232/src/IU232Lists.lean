import IU232Laws

/-! Least-Supports 669–691. The only support input is the simultaneous
finite-set identities. The converse uses two fresh arrays and sections of
the Borel event that one fixed label occurs. -/

open Set Filter Function MeasureTheory
open scoped Classical
namespace InvariantsUniversality.PrimeExtension.SingleRows
noncomputable section

inductive Action where
  | bits
  | perm

def Moves : Action → Tape → Tape → Prop
  | .bits, x, y => ∀ n : ℕ, {i | x (Nat.pair n i) ≠ y (Nat.pair n i)}.Finite
  | .perm, x, y => ∃ e : Equiv.Perm ℕ, ∀ n i, x (Nat.pair (e n) i) = y (Nat.pair n i)

/-- Borel partial enumeration. Only defined entries contribute labels. -/
structure Roster where
  dom : ℕ → Set Tape
  val : ℕ → Tape → Tape
  md : ∀ i, MeasurableSet (dom i)
  mv : ∀ i, Measurable (val i)

def Roster.labels (A : Roster) (x : Tape) : Set Tape :=
  {z | ∃ i, x ∈ A.dom i ∧ A.val i x = z}

theorem Roster.hit (A : Roster) (z : Tape) : MeasurableSet {x | z ∈ A.labels x} :=
  (Measurable.exists fun i => (measurableSet_setOfPred.mp (A.md i)).and
    ((A.mv i).eq (measurable_const (a := z)))).setOf

def retained (L : Law) (A : Roster) (F : Finset ℕ) (x : Tape) : Set Tape :=
  {z | ∀ᶠ y in L.one, z ∈ A.labels (mix (F : Set ℕ) x y)}

def block (L : Law) (A : Roster) (F : Finset ℕ) (x : Tape) : Set Tape :=
  retained L A F x \ ⋃ E ⊂ F, retained L A E x

/-- The finite-support part of §2.1.1 for one Borel list at a time.
The disjointness of D also applies to every restricted union. -/
def LeastSupport (L : Law) (σ : Action) : Prop :=
  ∀ A : Roster, (∀ x y, Moves σ x y → A.labels x = A.labels y) →
  ∀ᶠ x in L.one,
    (∀ S T, retained L A S x ∩ retained L A T x = retained L A (S ∩ T) x) ∧
    A.labels x = ⋃ F, block L A F x ∧
    (∀ S, retained L A S x = ⋃ F ⊆ S, block L A F x) ∧
    Pairwise (fun F G => Disjoint (block L A F x) (block L A G x))

def active (L : Law) (A : Roster) : Set ℕ :=
  {n | ∃ F : Finset ℕ, n ∈ F ∧ ∃ᶠ x in L.one, (block L A F x).Nonempty}

def erases (L : Law) (A : Roster) (s : Set ℕ) : Prop :=
  ∀ᶠ p in L.two, A.labels p.1 = A.labels (mix s p.2 p.1)

theorem mix_compl (s : Set ℕ) (x y : Tape) : mix sᶜ x y = mix s y x := by
  funext i
  simp [mix]

theorem Law.first (L : Law) {P : Tape → Prop} (h : ∀ᶠ x in L.one, P x) :
    ∀ᶠ p in L.two, P p.1 := by
  have eq (x y : Tape) : mix univ x y = x := by funext i; simp [mix]
  simpa only [eq] using (L.splice univ).mpr h

theorem Law.fresh (L : Law) (s : Set ℕ) {P : Tape → Prop} (h : ∀ᶠ x in L.one, P x) :
    ∀ᶠ p in L.two, P (mix s p.2 p.1) := by
  simpa only [mix_compl] using (L.splice sᶜ).mpr h

private theorem block_eq {L : Law} {A : Roster} {s : Set ℕ} {F : Finset ℕ}
    (h : ∀ n ∈ F, n ∉ s) (x y : Tape) :
    block L A F x = block L A F (mix s y x) := by
  have eq (E : Finset ℕ) (he : E ⊆ F) :
      retained L A E x = retained L A E (mix s y x) := by
    have same (w : Tape) : mix (E : Set ℕ) (mix s y x) w = mix E x w := by
      funext i
      by_cases hi : i.unpair.1 ∈ E
      · simp [mix, hi, h _ (he hi)]
      · simp [mix, hi]
    simp only [retained, same]
  unfold block
  rw [eq F (by rfl)]
  exact congrArg _ (iUnion_congr fun E => iUnion_congr fun hE => eq E hE.1)

variable {L : Law} {A : Roster} {s : Set ℕ} {σ : Action}

/-- For fixed old rows F, resampling s leaves R = F ∖ s fixed. A label
retained by F must then be retained by R. This implication alone is
enough to rule out a nonnegligibly occupied block meeting s. -/
private theorem drop_rows (h : erases L A s) (F : Finset ℕ) :
    ∀ᶠ x in L.one, retained L A F x ⊆ retained L A (F.filter (· ∉ s)) x := by
  let R := F.filter (· ∉ s)
  have old := L.sections ((L.splice (F : Set ℕ)).mpr (L.sections h))
  refine old.mono fun x hx z hz => ?_
  let P (w : Tape) := z ∈ A.labels (mix R x w)
  have mP : MeasurableSet {w | P w} :=
    (A.hit z).preimage ((measurable_mix R).comp (measurable_const.prodMk measurable_id))
  apply (L.splice sᶜ (P := P)).mp
  apply L.join (mP.preimage (measurable_mix _))
  refine (hx.and hz).mono fun y hy => hy.1.mono fun w hw => ?_
  have eq : mix (R : Set ℕ) x (mix sᶜ y w) = mix s w (mix F x y) := by
    funext i
    by_cases hi : i.unpair.1 ∈ s <;> simp [mix, R, hi]
  change z ∈ A.labels (mix (R : Set ℕ) x (mix sᶜ y w))
  rw [eq, ← hw]
  exact hy.2

theorem principal (ls : LeastSupport L σ)
    (sym : ∀ x y, Moves σ x y → A.labels x = A.labels y) :
    erases L A s ↔ s ⊆ (active L A)ᶜ := by
  constructor
  · rintro h n hn ⟨F,hnF,hF⟩
    obtain ⟨x,⟨z,hz,hz'⟩,hx⟩ := (hF.and_eventually (drop_rows h F)).exists
    have sub : F.filter (· ∉ s) ⊂ F :=
      ⟨Finset.filter_subset _ _,fun he => (Finset.mem_filter.mp (he hnF)).2 hn⟩
    exact hz' (mem_iUnion₂.mpr ⟨_,sub,hx hz⟩)
  · intro h
    have quiet (F : Finset ℕ) :
        ∀ᶠ x in L.one, (block L A F x).Nonempty → ∀ n ∈ F, n ∉ s := by
      by_cases hF : ∃ᶠ x in L.one, (block L A F x).Nonempty
      · exact Eventually.of_forall fun _ _ n hn hs => h hs ⟨F,hn,hF⟩
      · exact (not_frequently.mp hF).mono fun _ hx hf => (hx hf).elim
    have good := (ls A sym).and (eventually_countable_forall.mpr quiet)
    refine ((L.first good).and (L.fresh s good)).mono fun p hp => ?_
    rw [hp.1.1.2.1, hp.2.1.2.1]
    refine iUnion_congr fun F => ?_
    by_cases hf : ∀ n ∈ F, n ∉ s
    · exact block_eq hf _ _
    · exact (not_nonempty_iff_eq_empty.mp (mt (hp.1.2 F) hf)).trans
        (not_nonempty_iff_eq_empty.mp (mt (hp.2.2 F) hf)).symm

theorem constant_list (ls : LeastSupport L σ)
    (sym : ∀ x y, Moves σ x y → A.labels x = A.labels y)
    (single : ∀ n, erases L A {n}) : ∃ z, ∀ᶠ x in L.one, A.labels x = A.labels z := by
  have h : erases L A univ := (principal ls sym).mpr
    fun n _ => (principal ls sym).mp (single n) (mem_singleton n)
  obtain ⟨z,hz⟩ := (L.sections h).exists
  have eq (x : Tape) : mix univ x z = x := by funext i; simp [mix]
  exact ⟨z, hz.mono fun x hx => by simpa only [eq] using hx.symm⟩

end
#print axioms principal
#print axioms constant_list
end InvariantsUniversality.PrimeExtension.SingleRows
