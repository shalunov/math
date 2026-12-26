import IU225Graph
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {C : Ctx M Γ} {r s : Γ → Real M} {i : Γ → N M}

theorem realJoinV (hr : RV C r) (hs : RV C s) :
    RV C (fun t => join (r t) (s t)) := by
  simp only [join_eq]
  apply FnV.tape
  unfold FnV inter div2 toggle bit
  wfo <;> first | exact hr.up | exact hs.up | exact hr.up.up

/-- Rows of a single fair tape read using the public internal pairing.
No assumption that the model contains any outside tapes. -/
def row (r : Real M) (i : N M) :=
  view M (collect M fun j => M.mem (cp i j).v r.v)
theorem rowV (hr : RV C r) (hi : Num C i) :
    RV C (fun t => row (r t) (i t)) := by
  unfold row collect
  apply RV.view; apply V.pick (V.const _)
  wfo <;> first | exact hr.up | exact hs.up | exact hr.up.up
theorem row_spec (r : Real M) (i j : N M) :
    M.mem j.v (row r i).v ↔ M.mem (cp i j).v r.v := by
  let P := fun j => M.mem (cp i j).v r.v
  have d : D (base M) (fun x => P (asN M x)) := by unfold P; fd
  obtain ⟨b,h⟩ := sep M.omega d
  have e : collect M P = b :=
    pick_spec (p:=fun s => ∀ x, M.mem x s ↔ M.mem x M.omega ∧ P (asN M x)) h
      (fun z hz => M.ext _ _ fun x => (hz x).trans (h x).symm)
  let x : Real M := ⟨b,fun z hz => ((h z).mp hz).1⟩
  change M.mem j.v (view M (collect M P)).v ↔ _
  rw [e,show view M b = x from view_eq x]
  exact (show M.mem j.v b ↔ P j by rw [h,asN_v,and_iff_right j.ok])

def sample (A : ListCode M) (r : Real M) (i : N M) :=
  degree (join (A.baseAt (lo i)) (row r i))
theorem sampleV (A : ListCode M) (hr : RV C r) (hi : Num C i) :
    V C (fun t => sample A (r t) (i t)) :=
  V.degree (realJoinV (RV.view ((V.const A.bases).rd hi.lo.v)) (rowV hr hi))
def Draw (A : ListCode M) (r : Real M) (a : M.obj) :=
  Exact A a ∧ ∀ i, A.Pos i → get a i = sample A r i
theorem draw_exists (A : ListCode M) (r : Real M) : ∃ a, Draw A r a := by
  obtain ⟨a,h⟩ := seq_exists M (f:=sample A r)
    (sampleV A (RV.const _) (Num.norm (V.root _)))
  obtain ⟨b,e,k⟩ := normalize A a
  exact ⟨b,e,fun i hi => (k i hi).trans (h i)⟩
theorem Draw.rows {A : ListCode M} {r : Real M} {a : M.obj} (v : Draw A r a) :
    Rows A a := fun i hi => ⟨_,v.2 i hi⟩
theorem drawD (A : ListCode M) {f : Γ → M.obj} (hr : RV C r) (hf : V C f) :
    D C (fun t => Draw A (r t) (f t)) := by
  unfold Draw
  apply D.and (exactD _ hf)
  apply D.allN; apply D.imp; · wfo
  apply V.eq; · wfo
  exact sampleV _ hr.up (by fd)

def powTwo (n : N M) := iter 1 (fun _ t => plus t t) n
def cost (onSet lens : M.obj) (b n : N M) :=
  iter 0 (fun j t => if Has onSet j then
    plus t (powTwo (cut b (val M lens j))) else t) n
/-- Each internal finite sum is computed with a common dyadic denominator
2^b. Disabled indices cost zero. -/
def Budget (onSet lens : M.obj) (k : N M) :=
  ∀ n : N M, ∃ b : N M, k ≤ b ∧
    (∀ i : N M, i < n → val M lens i ≤ b) ∧
    cost onSet lens b n ≤ powTwo (cut b k)
def Covers (onSet lens bits : M.obj) (r : Real M) :=
  ∃ i : N M, Has onSet i ∧ ∀ j : N M, j < val M lens i →
    (M.mem j.v r.v ↔ Has bits (cp i j))
/-- The complement has arbitrarily small countable fair cylinder covers.
Every cover, bound, partial sum and tape belongs to this one model. -/
def Full (P : Real M → Prop) :=
  ∀ k : N M, ∃ onSet lens bits, Budget onSet lens k ∧
    ∀ r : Real M, ¬ P r → Covers onSet lens bits r
theorem Full.mono {P Q : Real M → Prop} (u : Full P) (h : ∀ r, P r → Q r) :
    Full Q := by
  intro k
  obtain ⟨a,b,c,l,w⟩ := u k
  exact ⟨a,b,c,l,fun r v => w r (fun e => v (h r e))⟩
theorem full_congr {P Q : Real M → Prop} (h : ∀ r, P r ↔ Q r) :
    Full P ↔ Full Q := ⟨fun l => l.mono fun r => (h r).mp,fun l => l.mono fun r => (h r).mpr⟩

theorem budgetD {f g : Γ → M.obj} (hf : V C f) (hg : V C g) (hi : Num C i) :
    D C (fun t => Budget (f t) (g t) (i t)) := by
  unfold Budget cost powTwo Has; wfo
theorem coversD {f g h : Γ → M.obj} (hf : V C f) (hg : V C g) (hh : V C h) (hr : RV C r) :
    D C (fun t => Covers (f t) (g t) (h t) (r t)) := by
  unfold Covers Has; wfo; exact hr.up.up

/-- Membership of a test in the full law is itself first-order definable. -/
theorem testD (B : ListCode M) (y : N M) {f : Γ → M.obj} (hf : V C f) :
    D C (fun t => Full (fun r => M.mem (sample B r y) (f t))) := by
  unfold Full
  repeat' first | with_reducible apply budgetD | with_reducible apply coversD
                | with_reducible apply sampleV | wstep
end IU225
