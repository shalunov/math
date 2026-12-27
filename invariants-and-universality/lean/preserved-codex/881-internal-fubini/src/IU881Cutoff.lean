import IU881Patch
/-! Demand an actual length that preserves the disagreement for
every continuation. Truncating a specifically marked open cover
produces this length at any prescribed error budget. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO
variable {U C : Real M}

def safe (U C : Real M) (n w m : N M) (z : Real M) :=
  ∀ y : Real M, Agree (preview n w z) y m → separated U C n (frontTape z) y

theorem safeD (U C : Real M) {l : Γ → N M} (d : Num A i) (e : Num A j)
    (a : Num A l) (v : RV A r) :
    D A fun t => safe U C (i t) (j t) (l t) (r t) := by
  apply allR
  have y := RV.view (V.last A)
  exact (agreeD (previewV d.up e.up v.up) y a.up).imp
    (separatedD U C d.up (selectV (ev_in M) v.up) y)

theorem safe_mono (h : m ≤ l) {z : Real M} (e : safe U C n k m z) :
    safe U C n k l z := fun _ a => e _ (a.mono h)

def splitLaw (a H : M.obj) :=
  joint (fun x y : Real M => value M M.omega a H x ≠ value M M.omega a H y ∧
    ∀ n, retained M.omega a H n x y)

theorem preview_diff (h : splitLaw (M:=M) a H) (t : charts a H U C) (n w : N M) :
    Fair M fun z => separated U C n (frontTape z) (preview n w z) := by
  apply ((swap_joint (fun x y : Real M => value M M.omega a H x ≠ value M M.omega a H y ∧
    ∀ n, retained M.omega a H n x y)).mp h).mono
  intro z e
  apply sep_diff t
  rw [preview_value,e.2 n]
  exact Ne.symm e.1

theorem found_length (h : splitLaw (M:=M) a H) (t : charts a H U C)
    (k n w : N M) : ∃ m, estimate k (safe U C n w m) := by
  let p := fun (_ : N M) v => ∀ z : Real M, InCyl z v → safe U C n w (lo v) z
  have i := (Num.norm (V.root M)).hi
  have z := RV.view (V.last (base M))
  obtain ⟨B,b⟩ := mark_set p (by
    apply allR
    exact (inCylD z i.up).imp (safeD U C (Num.const _) (Num.const _) i.lo.up z))
  have g : Fair M (OpenAt B 0) := by
    apply (preview_diff h t n w).mono
    intro x hx
    obtain ⟨m,e⟩ := sep_local hx
    refine ⟨_,(b _ _).mpr (fun y u => ?_),own x (ev m)⟩
    have r := preview_local n w (agreeCyl u)
    rw [Cyl,lo_tab]
    intro y' v
    apply e _ _ r.1
    intro j hj
    exact (r.2 _ hj).trans (v _ (tll hj (leP _ _)))
  obtain ⟨m,s⟩ := estimate_stage g k
  refine ⟨m,s.mono ?_⟩
  rintro x ⟨u,le,v,e⟩
  exact safe_mono le ((b _ _).mp v x e)

def attains (U C : Real M) (k n w m : N M) :=
  estimate (S (plus k n)) (safe U C n w m)

def lengthAt (U C : Real M) (k n w : N M) := minim (attains U C k n w)

theorem attainsD (U C : Real M) (k : N M) {l : Γ → N M}
    (d : Num A i) (e : Num A j) (a : Num A l) :
    D A fun t => attains U C k (i t) (j t) (l t) :=
  estimateD (p:=fun t => safe U C (i t) (j t) (l t))
    ((Num.const k).add d).s (safeD U C d.up e.up a.up (RV.view (V.last _)))

theorem lengthStep (U C : Real M) (k : N M) : Step (lengthAt U C k) :=
  fun {_} {_} {r} {s} d e => minD (P:=fun t => attains U C k (r t) (s t))
    (attainsD U C k d.up e.up (Num.norm (V.last _)))

theorem length_fits (h : splitLaw (M:=M) a H) (t : charts a H U C)
    (k n w : N M) :
    attains U C k n w (lengthAt U C k n w) :=
  (min_spec (P:=attains U C k n w) (fun v => attainsD U C k (Num.const _) (Num.const _) v)
    (found_length h t _ n w)).1

end IU881.Freeze
