import FirstJump.Internal.Estimates.Precision

/-! Internal geometric telescoping. The induction formula refers only to
the numerical stage data and two dyadic comparisons, even when callers
index families of these estimates by arbitrary parameters. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open Dyad
variable {F G : N M → Dyad M} {r c i j d : N M}

def InternalSeq (F : N M → Dyad M) : Prop :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M}, Num A I → Valid A (fun z => F (I z))

def tail (c d : N M) : Dyad M := ⟨ev c,d⟩

def Close (a b e : Dyad M) := a ≤ b+e ∧ b ≤ a+e

def Steps (r c : N M) (F : N M → Dyad M) : Prop :=
  ∀ d, r ≤ d → Close (F (S d)) (F d) ⟨c,d⟩

theorem upper_step {a b : Dyad M} (h : b ≤ a+⟨c,d⟩) :
    b+tail c (S d) ≤ a+tail c d :=
  le_le (mono h (le_self _)) (le_le (assoc _ _ _) (mono (le_self _) (halves _ _)))

theorem lower_step {a b x y : Dyad M} (h : a ≤ b+⟨c,d⟩)
    (p : x+tail c d ≤ a+y) : x+tail c (S d) ≤ b+y :=
  squeeze (le_le (mono (le_self _) (halves _ _)) p) h

theorem telescope (u : InternalSeq F) (step : Steps r c F) (l : r ≤ i) (v : i ≤ j) :
    (F j + tail c j ≤ F i + tail c i) ∧
    (F i + tail c j ≤ F j + tail c i) := by
  apply D.ind (r:=fun t => i ≤ t →
    (F t + tail c t ≤ F i + tail c i) ∧ (F i + tail c t ≤ F t + tail c i)) _ _ _ j v
  · let t := Num.norm (V.root M)
    have w : Valid (base M) (fun z => tail c (asN M z)) := ⟨Num.const _,t⟩
    exact ((Num.const _).le t).imp ((((u t).plusD w).le (Valid.const _)).and
      (((Valid.const _).plusD w).le ((u t).plusD (Valid.const _))))
  · intro h
    have e := anti h (zle _)
    rw [e]
    exact ⟨le_self _,le_self _⟩
  intro n ih b
  rcases b with e|e
  · rw [e]
    exact ⟨le_self _,le_self _⟩
  have a := ltS.mp e
  have f := step n (ll l a)
  exact ⟨le_le (upper_step f.1) (ih a).1,lower_step f.2 (ih a).2⟩

theorem bound (u : InternalSeq F) (step : Steps r c F) (l : r ≤ i) (v : i ≤ j) :
    Close (F j) (F i) (tail c i) := by
  obtain ⟨a,b⟩ := telescope u step l v
  exact ⟨le_le (add_right _ _) a,le_le (add_right _ _) b⟩

theorem Close.enlarge {a b e f : Dyad M} (h : Close a b e) (g : e ≤ f) : Close a b f :=
  ⟨le_le h.1 (mono (le_self _) g),le_le h.2 (mono (le_self _) g)⟩

def threshold (r c k : N M) := plus r (plus (ev c) k)

/-- The cutoff depends only on the settled-prefix depth and drift cost. -/
theorem cauchy (u : InternalSeq F) (step : Steps r c F) (k : N M)
    (l : threshold r c k ≤ i) (v : threshold r c k ≤ j) :
    Close (F j) (F i) (unit k) := by
  rcases total i j with m|m
  · exact (bound u step (ll (leP _ _) l) m).enlarge
      (le_of (vanishes (ll (leQ _ _) l)))
  have h := (bound u step (ll (leP _ _) v) (le_of_lt m)).enlarge
    (le_of (vanishes (ll (leQ _ _) v)))
  exact ⟨h.2,h.1⟩

theorem uniform_cauchy {ι : Type u} {H : ι → N M → Dyad M}
    (u : ∀ x, InternalSeq (H x)) (step : ∀ x, Steps r c (H x)) (k : N M) :
    ∃ b, ∀ i, b ≤ i → ∀ j, b ≤ j → ∀ x, Close (H x j) (H x i) (unit k) :=
  ⟨threshold r c k,fun _ hi _ hj x => cauchy (u x) (step x) k hi hj⟩

end FirstJump.Internal.Estimates
