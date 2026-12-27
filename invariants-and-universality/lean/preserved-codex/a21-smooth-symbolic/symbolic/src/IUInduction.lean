import IUDecoration

/-! Odometer and twisted words indexed by the same rows of the actual torus recipe. -/
noncomputable section
open Function Equiv Filter Topology
namespace ToralAbC.Symbolic.Rule
open Decoration

variable (e : Tolerances)

abbrev Row (n : ℕ) := Fin (height e n)
abbrev Position (n : ℕ) := Fin (length e n)
def old (n : ℕ) (w : Word Bits (n+1)) (j : Row e (n+1)) (i : Position e n) : Row e n :=
  (rule e n).letters w (i,finCongr (height_next n e) j)

theorem row_decode (n : ℕ) {w v : Word Bits (n+1)} {j k : Row e (n+1)}
    (h : ∀ i, old e n w j i = old e n v k i) : w = v ∧ j = k := by
  obtain ⟨hw,hj⟩ := (stage_criteria n e).2.1 w v (finCongr (height_next n e) j)
    (finCongr (height_next n e) k) h
  exact ⟨hw,(finCongr (height_next n e)).injective hj⟩

theorem denom (n : ℕ) :
    (angle e (n+1)).q = length e n * ell e n * (angle e n).q * (angle e n).q := by
  unfold angle phase
  rw [Recipe.recurrence]
  rfl

def join (decorate : Bool) (n : ℕ) (f : Position e n → List Letter) : List Letter :=
  if decorate then twist n (angle e n) (columns e n) (ell e n) f else cat f

def heightWord (decorate : Bool) : ℕ → ℕ
  | 0 => 1
  | n+1 => if decorate then (angle e (n+1)).q else length e n * heightWord decorate n

theorem real_length (n : ℕ) : heightWord e true n = (angle e n).q := by
  cases n <;> rfl

def name (decorate : Bool) : (n : ℕ) → Word Bits n → Row e n → List Letter
  | 0,_,j => [Sum.inl (show Fin (2^12) from j)]
  | n+1,w,j => join e decorate n fun i => name decorate n (prev w) (old e n w j i)

theorem name_length (b : Bool) (n : ℕ) (w : Word Bits n) (j : Row e n) :
    (name e b n w j).length = heightWord e b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [name,heightWord]
    cases b with
    | false => exact cat_length (fun i => ih (prev w) (old e n w j i))
    | true =>
      have h : ∀ i, (name e true n (prev w) (old e n w j i)).length = (angle e n).q :=
        fun i => (ih _ _).trans (real_length e n)
      exact (twist_length (n := n) (a := angle e n) (c := columns e n) (ell_two n e) h).trans
        (denom e n).symm

theorem join_inj (b : Bool) (n : ℕ) {f g : Position e n → List Letter}
    (hf : ∀ i, (f i).length = heightWord e b n)
    (hg : ∀ i, (g i).length = heightWord e b n) (he : join e b n f = join e b n g) : f = g := by
  cases b with
  | false => exact funext (cat_inj hf hg he)
  | true =>
    rw [real_length] at hf hg
    exact twist_inj (n := n) (a := angle e n) (l := ell e n) (c := columns e n)
      (ell_two n e) hf hg he

/-- A row of either construction decodes both its entire bit history and its label. -/
theorem decode (b : Bool) (n : ℕ) {w v : Word Bits n} {j k : Row e n}
    (h : name e b n w j = name e b n v k) : w = v ∧ j = k := by
  induction n with
  | zero =>
    rw [name,name] at h
    exact ⟨funext fun i => Fin.elim0 i,Sum.inl.inj (List.cons.inj h).1⟩
  | succ n ih =>
    rw [name,name] at h
    have he := join_inj e b n (fun i => name_length e b n (prev w) (old e n w j i))
      (fun i => name_length e b n (prev v) (old e n v k i)) h
    exact row_decode e n fun i => (ih (congrFun he i)).2

def language (b : Bool) (n : ℕ) (w : Word Bits n) := Set.range (name e b n w)
def indexEquiv (b : Bool) (n : ℕ) (w : Word Bits n) :
    Row e n ≃ language e b n w :=
  Equiv.ofInjective _ (fun _ _ h => (decode e b n h).2)

def κ (n : ℕ) (w : Word Bits n) : language e false n w ≃ language e true n w :=
  (indexEquiv e false n w).symm.trans (indexEquiv e true n w)

theorem κ_name (n : ℕ) (w : Word Bits n) (j : Row e n) :
    κ e n w (indexEquiv e false n w j) = indexEquiv e true n w j := by
  simp [κ]

def selected (b : Bool) (n : ℕ) (T : Trees) (j : Row e n) := name e b n (cut (bits T) n) j

theorem selected_injective (b : Bool) (n : ℕ) {T S : Trees} {j k : Row e n} :
    selected e b n T j = selected e b n S k ↔
      cut (bits T) n = cut (bits S) n ∧ j = k := by
  refine ⟨decode e b n,?_⟩
  rintro ⟨h,rfl⟩
  unfold selected;rw [h]

theorem selected_local (b : Bool) (n : ℕ) (T : Trees) :
    ∀ᶠ S in 𝓝 T, selected e b n S = selected e b n T := by
  have hc : Continuous (fun S : Trees => cut (bits S) n) :=
    continuous_pi fun i => (continuous_apply i.val).comp bits_continuous
  have ho : IsOpen ({cut (bits T) n} : Set (Word Bits n)) := isOpen_discrete _
  filter_upwards [(ho.preimage hc).mem_nhds (show cut (bits T) n ∈ ({cut (bits T) n} :
    Set (Word Bits n)) from Set.mem_singleton _)] with S hs
  exact funext fun _ => (selected_injective e b n).mpr ⟨hs,rfl⟩

theorem history_inj (b : Bool) {T S : Trees}
    (h : ∀ n, ∃ i j, selected e b n T i = selected e b n S j) : T = S := by
  apply bits_injective
  funext n
  obtain ⟨i,j,he⟩ := h (n+1)
  exact congrFun ((selected_injective e b _).mp he).1 ⟨n,Nat.lt_succ_self n⟩

end ToralAbC.Symbolic.Rule
