import GenericSelection1796

/-! Sets of identities can themselves be new subsets in the generic world.
The lower bound uses the simultaneous calculation at the countably many
primes. For the upper bound selection tests all identities in a table. -/
noncomputable section
namespace IU1796.Groups
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open InvariantsUniversality.ModelHistory InvariantsUniversality.LeftCompletion
open FixedCardinal FixedCardinal.SectionHost ZeroQuot
universe u
variable {n : ℕ}

def wordNumber : GroupWord (Fin n) → ℕ
  | .letter i => Nat.pair 0 i.val
  | .one => Nat.pair 1 0
  | .inv w => Nat.pair 2 (wordNumber w)
  | .mul w v => Nat.pair 3 (Nat.pair (wordNumber w) (wordNumber v))

theorem word_inj : Function.Injective (wordNumber (n := n)) := by
  intro a
  induction a with
  | letter i =>
    intro b e
    cases b <;> simp [wordNumber,Nat.pair_eq_pair] at e
    exact congrArg GroupWord.letter (Fin.ext e)
  | one =>
    intro b e
    cases b <;> simp [wordNumber,Nat.pair_eq_pair] at e
    rfl
  | inv w ih =>
    intro b e
    cases b <;> simp [wordNumber,Nat.pair_eq_pair] at e
    exact congrArg GroupWord.inv (ih e)
  | mul w v ih ik =>
    intro b e
    cases b <;> simp [wordNumber,Nat.pair_eq_pair] at e
    exact congrArg₂ GroupWord.mul (ih e.1) (ik e.2)

local instance countWords (n : ℕ) : Countable (GroupWord (Fin n)) := ⟨⟨wordNumber,word_inj⟩⟩

def PrimeClass (q : ℕ) (A : WTests.{u}) : Prop :=
  ∃ V : Field.{u}, Primes q V ∧ tests V = A

theorem prime_based {q : ℕ} {A : WTests.{u}} (p : PrimeClass q A) : CountableBased A := by
  obtain ⟨V,_,rfl⟩ := p
  exact ZeroQuot.base V

theorem prime_low (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ T : Set GroupIdentity, NontrivialVariety.{u} T →
      Low G (fun A => CountableBased A ∧ Laws T A) := by
  have low (q : ℕ) :
      ∀ᶠ M in club, q.Prime → ∀ G : Generic M C.{u}, Low G (PrimeClass q) := by
    by_cases hq : q.Prime
    · have computation : Calculated (PrimeClass.{u} q) := by
        refine calculate h _ (fun _ p => (prime_based p).1) ?_
        intro J hj H
        obtain ⟨V,_,p,_,_,_,m⟩ := (separated_misses h hj H).1 q hq
        exact ⟨tests V,⟨V,p,rfl⟩,m⟩
      exact (minimum h computation fun _ p => (prime_based p).1).mono fun _ m _ G =>
        low_of_minimum (m G)
    · exact Eventually.of_forall fun _ g => (hq g).elim
  filter_upwards [countably low] with M m G T ht
  obtain ⟨q,hq,ok⟩ := ZeroQuot.variety T ht
  apply low_mono (m q hq G)
  rintro _ ⟨V,hv,rfl⟩
  exact ⟨ZeroQuot.base V,ok V hv⟩

abbrev IdentitySlot := ULift.{u} GroupIdentity
def lawKey (A : WTests.{u}) : ULift.{u} (Set GroupIdentity) :=
  ⟨{w | ∀ a : Fin w.1 → A.Section, w.2.1.eval a = w.2.2.eval a}⟩

def lawTest (f : IdentitySlot.{u} → C.{u}) (A : WTests.{u}) : C.{u} :=
  ⨅ w : GroupIdentity, f ⟨w⟩ ⇨ Ground (w ∈ (lawKey A).down) C

def InternalLaws {M : Hull.{u}} (G : Generic M C.{u}) (T : Set GroupIdentity) : Prop :=
  IsTable G (fun i : Trace M IdentitySlot.{u} => i.val.down ∈ T)

theorem new_varieties (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ T : Set GroupIdentity,
      InternalLaws G T → NontrivialVariety.{u} T →
      Minimum G (fun A => CountableBased A ∧ Laws T A) := by
  have test (f : IdentitySlot.{u} → C.{u}) (A : WTests.{u}) :=
    allCount fun w : GroupIdentity =>
      (Truth.atom (f ⟨w⟩)).imp (truth_ground (w ∈ (lawKey A).down))
  unfold Truth at test
  filter_upwards [prime_low h,select_bound h lawKey (profile_bound _),
    tables (B := C.{u}) IdentitySlot.{u},countably fun w : GroupIdentity => has (ULift.up.{u} w),
    diagonalS fun f => (own (lawTest f)).and (diagonal (test f))]
    with M low sel tab allw dec G T ht hv
  obtain ⟨f,hf,read⟩ := (tab G _).mpr ht
  refine sel G _ (dec f hf).1 (fun A D e => by unfold lawTest; rw [e]) _ ?_ (low G T hv)
  intro A ha
  apply and_congr_right'
  unfold lawTest
  rw [(dec f hf).2 _ ha G]
  have e (w : GroupIdentity) : G.holds (f ⟨w⟩) ↔ w ∈ T := read ⟨⟨w⟩,allw w⟩
  exact ⟨fun p w q => p w ((e w).mp q),fun p w q => p w ((e w).mpr q)⟩

end IU1796.Groups
