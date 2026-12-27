import F223Walk
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}

def Root (G : M.obj) (r : Real M) := rep G r 0
theorem rootD (G : M.obj) : SignalD M (Root G) := fun r => repD G r (Num.const _)

theorem sameD {r s : Γ → Real M} (a : RV A r) (b : RV A s) :
    D A (fun i => r i = s i) :=
  (a.v.eq b.v).congr fun _ => ⟨Real.ext,fun e => congrArg Real.v e⟩

/-- A single-valued internal partial relation recovering input reals
from a raw observation and an integer suffices. -/
def RelationD (M : Model.{u}) (H : Real M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {r s : Γ → Real M} {i : Γ → N M},
    RV A r → Num A i → RV A s → D A (fun j => H (r j) (i j) (s j))

variable {Z : Real M → N M → Real M → Prop}
def number (G : M.obj) (Z : Real M → N M → Real M → Prop) (r : Real M) :=
  minim (fun j => Z (Root G r) j r)

def guess (Z : Real M → N M → Real M → Prop) (_ j : N M) (x : Real M) (w : N M) :=
  minim (fun b => ∃ r, Z x j r ∧ bit r (lo w) = b)

theorem numberD (G : M.obj) (d : RelationD M Z) : Indices M (fun _ r => number G Z r) := by
  intro Γ A i r _ a
  apply minD (P:=fun z j => Z (Root G (r z)) j (r z))
  exact d (rootD G a.up) (Num.norm (V.last A)) a.up

theorem guessD (d : RelationD M Z) : PredictorD M (guess Z) := by
  intro Γ A i j k r _ b a c
  apply minD (P:=fun z t => ∃ x, Z (r z) (j z) x ∧ bit x (lo (k z)) = t)
  apply D.exR
  let x := RV.view (V.last A.up)
  exact (d a.up.up b.up.up x).and ((bitD x c.up.up.lo).eq (Num.norm (V.last A)).up)

theorem inverse_predicts (d : RelationD M Z)
    (u : ∀ y j r s, Z y j r → Z y j s → r = s)
    (e : AE M (fun r => ∃ j, Z (Root G r) j r)) : Eventual G 1 := by
  refine ⟨fun _ r => number G Z r,guess Z,numberD G d,guessD d,e.imp ?_⟩
  intro r h i l
  have b : Z (Root G r) (number G Z r) r :=
    (min_spec (P:=fun j => Z (Root G r) j r)
      (fun a => d (RV.const _) a (RV.const _)) h).1
  obtain rfl : i = 0 := (ltS.mp l).resolve_right (lt0 _)
  refine ⟨0,fun j _ => ?_⟩
  let v := number G Z r
  let P := fun k => ∃ s, Z (Root G r) v s ∧ bit s (lo (Cyl r j)) = k
  have a : LocalPred M P := by
    intro Γ A k t
    apply D.exR
    let s := RV.view (V.last A)
    exact (d (RV.const _) (Num.const _) s).and ((bitD s (Num.const _)).eq t.up)
  have p : P (bit r j) := ⟨r,b,by rw [Cyl,lo_tab]⟩
  change minim P = bit r j
  obtain ⟨s,z,y⟩ := (min_spec a ⟨_,p⟩).1
  rw [u _ _ _ _ z b,Cyl,lo_tab] at y
  exact y.symm

def Saturated (x : Real M) (P : Real M → Prop) (r : Real M) :=
  ∃ s, P s ∧ degree (join x s) = degree (join x r)

theorem saturate (ad : AD M) (x : Real M) (d : Region M P)
    (pos : ¬AE M (fun r => ¬P r)) : AE M (Saturated x P) := by
  have c := finite_countable (single_fin M M.empty)
  apply (zero_one_of_ad M ad c (fun t => Saturated x P (IU222FO.row M t M.empty)) ?_ ?_).resolve_right
  · intro q
    exact pos (q.subset (fun _ _ z => ⟨_,not_not.mp z,rfl⟩))
  · let r := RV.view ((V.root M).rd (V.const M.empty))
    apply D.exR
    let s := RV.view (V.last (base M))
    exact (d s).and ((V.degree ((RV.const x).join s)).eq (V.degree ((RV.const x).join r.up)))
  intro r t _ _ h
  unfold Saturated
  rw [jcong (x:=x) rfl (tail_degree (h _ (single_mem.mpr rfl)))]

end IU223FO.Fixed
