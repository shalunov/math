import RR.ModelBoundary
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
def blank (M : Model.{u}) : Real M := ⟨M.empty,fun a h => (M.empty_spec a h).elim⟩

theorem zero_bit (M : Model.{u}) (i : N M) : bit (blank M) i = 0 := by
  rw [bit,ite_eq_right]
  exact M.empty_spec _

abbrev Null (M : Model.{u}) := bit (blank M)

/-- A decidable list of internal finite-evidence rules. A candidate rule
has input (output index, certificate) and returns an internal word of
positive queries. Neither computation reads the set being enumerated. -/
structure Op (M : Model.{u}) where
  live : N M → Prop
  need : Fn M
  test : Check (Null M) live
  asks : Computes (Null M) need

def Shows (s : N M) (X : Real M) : Prop :=
  ∀ j, j < lo s → bit X (look s j) = 1

def Fires (p : Op M) (X : Real M) (i w : N M) :=
  p.live (cp i w) ∧ Shows (p.need (cp i w)) X

def Hits (p : Op M) (X : Real M) (i : N M) := ∃ w, Fires p X i w

def run (p : Op M) (X : Real M) := tape (fun i => if Hits p X i then 1 else 0)
def Below (Y X : Real M) := ∃ p : Op M, run p X = Y
def graph (x : Real M) := code (bit x)

end Listing

/-- Positive outer measure internally at some dyadic scale. -/
def Positive (P : Real M → Prop) := ∃ k, ¬ Thin P k

/-- The record includes the source tape on its even coordinates. -/
def visible (g : Real M → Real M) (x : Real M) := Listing.graph (join x (g x))

/-- The output can read the fixed record. The fixed record with the source
graph can read the entire output. All list indices are model-internal. -/
def Recovers (g : Real M → Real M) (R x : Real M) :=
  Listing.Below R (visible g x) ∧
  Listing.Below (visible g x) (join R (Listing.graph x))

/-- The producer owns this proposition, uniformly for any actual selected
representative and exceptional code. -/
def Recovery : Prop := ∀ M : Model.{u}, AD M → DC M →
  ∀ (g : Real M → Real M) (E : Real M), Field (fun x => (g x).v) → Small E →
    (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
      degree (g x) = degree (g y)) →
    ∃ R, Positive (fun x => ¬AllOpen E x ∧ Recovers g R x)

/-- The consumer owns this proposition. The name and its exception are
fixed before selection of an output, its exception, and a recovered record. -/
def Extraction : Prop := ∀ M : Model.{u}, AD M → DC M → ∀ b : Real M,
  ∃ (a : Real M → Real M) (D : Real M), Field (fun x => (a x).v) ∧ Small D ∧
    (∀ x, ¬AllOpen D x → TLe b (a x) ∧ TLe x (a x)) ∧
    (∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y →
      degree (a x) = degree (a y)) ∧
    ∀ (g : Real M → Real M) (E R : Real M), Field (fun x => (g x).v) → Small E →
      (∀ x, ¬AllOpen E x → ¬AllOpen D x) →
      (∀ x, ¬AllOpen E x → TLe (a x) (g x) ∧ ¬TLe (g x) (a x)) →
      Positive (fun x => ¬AllOpen E x ∧ Recovers g R x) →
      ∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (a x) r

end RR.Internal
