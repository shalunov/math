import RR.ModelMixture
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

variable {F : N M → N M → N M → Prop} {V : Real M}
variable {u α β : Fn M} {e p : N M}

/-- A family of internal clopen answers above the same mesh,
with a dyadic score table and integer weights. -/
structure BatchLaw (U : N M → N M → Prop) (u : Fn M) (V : Real M)
    (d h r k j l : N M) where
  length : N M
  answers : N M → N M → N M → Prop
  codes : Fn M
  codeGraph : Inside codes
  coded : ∀ i, i < length → ∀ a w, answers i a w ↔ Mask (codes i) (cp a w)
  weights : Fn M
  values : Fn M
  scores : Fn M
  digits : N M
  index : N M
  range : index < l
  weightGraph : Inside weights
  valueGraph : Inside values
  scoreGraph : Inside scores
  nonzero : 0 < accum weights length
  bounded : ∀ i, values i ≤ pow digits
  plateau : ∀ i, i < h → Close u i j → values i = pow digits
  meets : ∀ i, i < length → Answer U (answers i) d h r k
  agrees : ∀ i, i < length → scores i = score (answers i) h (pow d) values
  law : LowerMixture V j index (mix scores weights length)
    (times (stretch (volume h (pow d)) digits) (accum weights length))

theorem low_response (b₀ : Inside u) (v : SeqDef M U) (s : ∀ i w, U i w → Level h w)
    (k₀ : MeshPoint U d h r k) (cap : Ceiling V l j₀ (plus p b) a)
    (q : a < pow b) (L : BatchLaw U u V d h r k j₀ l) :
    ∃ i, i < L.length ∧
    stretch (gridSize (no U (L.answers i)) (pow d)) r ≤ stretch (pow d) h ∧
    stretch (ballEnergy (L.answers i) u j₀ h (pow d)) p ≤ volume h (pow d) := by
  obtain ⟨i,g₀,y⟩ := mixture_low cap q L.range L.scoreGraph L.weightGraph L.nonzero
    (mass_pos d h L.digits) L.law
  obtain ⟨c,z,o⟩ := L.meets i g₀
  rw [L.agrees _ g₀] at y
  have e := llt (stretch_mono p (ball_score c b₀ L.valueGraph L.plateau (pow d))) y
  rw [stretch_swap _ L.digits] at e
  exact ⟨i,g₀,mesh_error v s k₀ c z o,cancel_stretch (.inr e)⟩

theorem missing_batch {B : Real M} {q : Op M}
    (w : Inside u) (y : Inside f) (z : Inside g)
    (cap : Ceiling V l j₀ (plus (precision m) b) a) (q₀ : a < pow b)
    (bad : FailsMesh B q f g u V k n m h d j₀ l) :
    let U := testRow B q f g k n m h
    ∃ x, x < pow (mesh m) ∧ MeshPoint U (plus d n) h (mesh m) x ∧
      ¬ Nonempty (BatchLaw U u V (plus d n) h (mesh m) x j₀ l) := by
  have v : SeqDef M (testRow B q f g k n m h) := testRowD B q y z k n m h
  have s (i r) (a : testRow B q f g k n m h i r) : Level h r := a.1
  obtain ⟨x,g,t⟩ := choose_mesh v s (plus d n) (mesh m)
  refine ⟨x,g,t,?_⟩
  rintro ⟨L⟩
  obtain ⟨i,p₀,e,r⟩ := low_response w v s t cap q₀ L
  obtain ⟨c,b,_⟩ := L.meets i p₀
  exact nlt r ((bad _ c b).resolve_left (nlt e)).1

end RR.Internal.Energy
