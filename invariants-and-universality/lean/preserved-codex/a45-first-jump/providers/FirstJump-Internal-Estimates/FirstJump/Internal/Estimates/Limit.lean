import FirstJump.Internal.Estimates.Tail
import J821Open

/-! The limit is specified by two strict cuts. Their defining quantifiers
are over the model's omega. Zero is allowed, so the lower cut can be empty. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open Dyad
variable {F : N M → Dyad M} {r c : N M} {a b : Dyad M}

def Under (r c : N M) (F : N M → Dyad M) (b : Dyad M) :=
  ∃ i, r ≤ i ∧ F i + tail c i < b

def Over (r c : N M) (F : N M → Dyad M) (a : Dyad M) :=
  ∃ i, r ≤ i ∧ a + tail c i < F i

theorem underD {R C : Γ → N M} {H : Γ → N M → Dyad M} {t : Γ → Dyad M}
    (vr : Num A R) (vc : Num A C) (vt : Valid A t)
    (vh : Valid A.up (fun z => H z.1 (asN M z.2))) :
    D A (fun z => Under (R z) (C z) (H z) (t z)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  have v : Valid A.up (fun z => tail (C z.1) (asN M z.2)) :=
    ⟨vc.up.add vc.up,i⟩
  exact (vr.up.le i).and ((vh.plusD v).lt ⟨vt.1.up,vt.2.up⟩)

theorem overD {R C : Γ → N M} {H : Γ → N M → Dyad M} {t : Γ → Dyad M}
    (vr : Num A R) (vc : Num A C) (vt : Valid A t)
    (vh : Valid A.up (fun z => H z.1 (asN M z.2))) :
    D A (fun z => Over (R z) (C z) (H z) (t z)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  have v : Valid A.up (fun z => tail (C z.1) (asN M z.2)) :=
    ⟨vc.up.add vc.up,i⟩
  have w : Valid A.up (fun z => t z.1) := ⟨vt.1.up,vt.2.up⟩
  exact (vr.up.le i).and ((w.plusD v).lt vh)

theorem Under.later (h : Under r c F b) (v : InternalSeq F) (u : Steps r c F) :
    ∃ d, ∀ i, d ≤ i → F i < b := by
  obtain ⟨d,m,w⟩ := h
  exact ⟨d,fun _ l => le_lt (bound v u m l).1 w⟩

theorem Over.later (h : Over r c F a) (v : InternalSeq F) (u : Steps r c F) :
    ∃ d, ∀ i, d ≤ i → a < F i := by
  obtain ⟨d,m,w⟩ := h
  refine ⟨d,fun i l => (total' (F i) a).resolve_left ?_⟩
  intro e
  exact not_lt (le_le (bound v u m l).2 (mono e (le_self _))) w

theorem cuts_ordered (v : InternalSeq F) (u : Steps r c F) (h : Over r c F a)
    (g : Under r c F b) : a < b := by
  obtain ⟨i,hi⟩ := h.later v u
  obtain ⟨j,hj⟩ := g.later v u
  exact le_lt (le_of (hi _ (leP i j))) (hj _ (leQ i j))

theorem located (r c : N M) (F : N M → Dyad M) (h : a < b) :
    Over r c F a ∨ Under r c F b := by
  obtain ⟨k,e⟩ := gap h
  let d := threshold r c (S k)
  have u : tail c d ≤ unit (S k) := le_of (vanishes (leQ _ _))
  rcases total' (F d) (a+tail c d) with l|l
  · exact .inr ⟨d,leP _ _,le_lt (le_le (mono l (le_self _)) (le_le (assoc _ _ _)
      (mono (le_self _) (le_le (mono u u) (two_halves k))))) e⟩
  exact .inl ⟨d,leP _ _,l⟩

theorem under_iff (h : InternalSeq F) (v : Steps r c F) :
    Under r c F b ↔ ∃ a, a < b ∧ ∃ d, ∀ i, d ≤ i → F i ≤ a := by
  constructor
  · rintro ⟨i,m,e⟩
    exact ⟨_,e,i,fun _ l => (bound h v m l).1⟩
  · rintro ⟨a,e,d,t⟩
    rcases located r c F e with g|g
    · obtain ⟨i,l⟩ := g.later h v
      exact (not_lt (t _ (leP d i)) (l _ (leQ d i))).elim
    exact g

/-- Exact finite-prefix dependence is needed only for the approximations,
whose horizon may grow with the stage and point. -/
def LocallyConstant (W : Real M → Prop) (H : Real M → Real M → Dyad M) :=
  ∀ x w, W w → ∃ m, ∀ x' w', W w' → Agree x x' m → Agree w w' m → H x w = H x' w'

def RelativeOpen (W : Real M → Prop) (P : Real M → Real M → Prop) :=
  ∀ x w, W w → P x w → ∃ m, ∀ x' w', W w' → Agree x x' m → Agree w w' m → P x' w'

theorem continuous_limit {W : Real M → Prop} {H : Real M → Real M → N M → Dyad M}
    (h : ∀ i, LocallyConstant W (fun x w => H x w i)) (r c : N M) (b : Dyad M) :
    RelativeOpen W (fun x w => Under r c (H x w) b) ∧
    RelativeOpen W (fun x w => Over r c (H x w) b) := by
  constructor
  · rintro x w g ⟨i,l,e⟩
    obtain ⟨m,t⟩ := h i x w g
    exact ⟨m,fun y z k f d => ⟨i,l,by rw [← show H x w i = H y z i from t y z k f d];exact e⟩⟩
  rintro x w g ⟨i,l,e⟩
  obtain ⟨m,t⟩ := h i x w g
  exact ⟨m,fun y z k f d => ⟨i,l,by rw [← show H x w i = H y z i from t y z k f d];exact e⟩⟩

end FirstJump.Internal.Estimates
