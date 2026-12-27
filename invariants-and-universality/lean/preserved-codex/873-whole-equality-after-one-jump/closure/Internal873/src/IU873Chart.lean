import IU873Regular
import IU873Majority
import IU873Reduction
/-! Extraction of a single positive closed inverse chart, allowing restriction
of the packed input to any specified definable conull event. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

open IU873.Machine (jump jumpV paddedD Recovers PieceDomain Crosses Leak chart_obstruction)

def Problem (B : Real M) (G : M.obj) (P : Real M → Prop) (p q : N M) (s : Real M) :=
  ∃ r, P r ∧ Recovers B G p q s r ∧ ¬ TLe s (jump (join B r))

theorem recoversD (B : Real M) (G : M.obj) {j : Γ → N M} {y : Γ → Real M}
    (t : Num A i) (w : Num A j) (v : RV A x) (u : RV A y) :
    D A fun z => Recovers B G (i z) (j z) (x z) (y z) := by
  apply D.and
  · apply D.allN
    let n := Num.norm (V.last A)
    exact (paddedD (joinV (RV.const _) v.up) t.up n).eq (bitD u.up n)
  apply D.exR
  let a := RV.view (V.last A)
  apply D.and (relD (V.const _) u.up a)
  apply D.allN
  let n := Num.norm (V.last A.up)
  exact (paddedD a.up w.up.up n).eq (bitD v.up.up n)

theorem problemD (B : Real M) (G : M.obj) {P : Real M → Prop} (d : Region M P)
    {j : Γ → N M} (t : Num A i) (w : Num A j) (v : RV A x) :
    D A fun z => Problem B G P (i z) (j z) (x z) := by
  apply D.exR
  let r := RV.view (V.last A)
  exact (d r).and ((recoversD B G t.up w.up v.up r).and
    (D.TLe v.up (jumpV (joinV (RV.const _) r))).neg)

def BadChart (B : Real M) (G : M.obj) (P : Real M → Prop) :=
  ∃ p q W k, Large W k ∧ ∀ a, ¬ OpenAt W 0 a → Problem B G P p q a

theorem positive_chart (ad : AD M) {B : Real M} {G : M.obj} {P : Real M → Prop}
    (d : Region M P) (h : Positive fun s => ∃ p q, Problem B G P p q s) :
    BadChart B G P := by
  let F := fun t => Problem B G P (lo t) (hi t)
  have pos : Positive (fun s => ∃ t, F t s) := by
    intro u
    apply h
    apply fair_mono u
    rintro s v ⟨p,q,w⟩
    exact v ⟨cp p q,by simpa only [F,lo_cp,hi_cp] using w⟩
  have a : ChoiceDef M F := fun i x => problemD B G d i.lo i.hi x
  obtain ⟨t,u⟩ := positive_index ad a pos
  obtain ⟨W,k,e,r⟩ := positive_closed ad (P:=F t) (fun v => a (Num.const _) v) u
  exact ⟨lo t,hi t,W,k,e,r⟩

theorem chart_spill {B : Real M} {G : M.obj} {C : Real M} {P : Real M → Prop}
    (g : Borel G C) (h : BadChart B G P) :
    ∃ p q W k, Large W k ∧ ∀ s, ¬ OpenAt W 0 s → ∃ r,
      P r ∧ Recovers B G p q s r ∧
      ∀ τ u j m, Crosses B r p τ u j m → ∀ b, ∃ n, b ≤ n ∧ Leak B r W p τ u j n := by
  obtain ⟨p,q,W,k,w,v⟩ := h
  have a : PieceDomain B G p q W := by
    intro s t
    obtain ⟨r,_,c,_⟩ := v s t
    exact ⟨r,c⟩
  refine ⟨p,q,W,k,w,fun s t => ?_⟩
  obtain ⟨r,d,c,b⟩ := v s t
  exact ⟨r,d,c,chart_obstruction g c a b⟩

end IU873
