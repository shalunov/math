import DGNativePathDescent
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Symbolic Decoration
open Nested.DualGauge
open scoped Classical
noncomputable section

variable (T : Trees) (e : Tolerances)
local notation "q" => widthAt T e
local notation "L" => copies T e

abbrev SpareReflected (n : Nat) := Fin (q n) × Fin (L n-5) × Fin (q n)
abbrev SiteDigits (n : Nat) := Fin (Twist.blocks n (q n)) × Fin (actual T e n).c.val

def targetSiteEquiv (n : Nat) : SiteDigits T e n ≃ Sites T e n :=
  ((Equiv.prodCongr Fin.revPerm Fin.revPerm).trans finProdFinEquiv).trans
    (finCongr (actual T e n).columns)

def terminalEquiv (n : Nat) : (SpareReflected T e n × Sites T e n) ≃ ActualProtected T e n :=
  (Equiv.prodCongr (Equiv.refl _) (targetSiteEquiv T e n).symm).trans
    ⟨fun p => (p.1.1,p.2.1,p.2.2,p.1.2.1,p.1.2.2),
      fun p => ((p.1,p.2.2.2.1,p.2.2.2.2),(p.2.1,p.2.2.1)),
      by rintro ⟨⟨a,b,c⟩,d,e⟩; rfl,
      by rintro ⟨a,b,c,d,e⟩; rfl⟩

theorem terminalEquiv_site (n : Nat) (p : SpareReflected T e n × Sites T e n) :
    targetSiteAt T e n (terminalEquiv T e n p) = p.2 := by
  change targetSiteEquiv T e n ((targetSiteEquiv T e n).symm p.2) = p.2
  exact Equiv.apply_symm_apply _ _

theorem terminalCentral_map (n : Nat) (z : ActualProtected T e n) :
    terminalCentral T e n (actualProtectedMap T e n z) ↔
      Window.central (Scale.p (n+1)) (actual T e n).F.grid.J
        (actual T e n).k (targetSiteAt T e n z).val := by
  constructor
  · rintro ⟨u,hu,hc⟩
    exact (actualProtectedMap T e n).injective hu ▸ hc
  · intro h
    exact ⟨z,rfl,h⟩

def noncentralCount (n : Nat) : Nat :=
  (Finset.univ.filter fun x : Sites T e n =>
    ¬ Window.central (Scale.p (n+1)) (actual T e n).F.grid.J (actual T e n).k x.val).card

theorem fail_terminal_count (n : Nat) (hl : 5≤L n) :
    failCount (terminalCentral T e n) ≤
      q n * Twist.blocks n (q n) * (actual T e n).c.val * 5 * q n +
      q n * (L n-5) * q n * noncentralCount T e n := by
  let E := (terminalEquiv T e n).toEmbedding.trans (actualProtectedMap T e n)
  let B : Fin (q (n+1)) → Prop := fun i => ¬ terminalCentral T e n i
  have h (a : SpareReflected T e n) :
      (Finset.univ.filter fun b : Sites T e n => B (E (a,b))).card ≤ noncentralCount T e n := by
    apply le_of_eq
    unfold noncentralCount
    congr 1
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,B]
    change (¬terminalCentral T e n (actualProtectedMap T e n (terminalEquiv T e n (a,v)))) ↔ _
    rw [terminalCentral_map,terminalEquiv_site]
  have he := finite_protection_error E B (noncentralCount T e n) (fun a => by
    convert h a using 1
    congr 1
    ext z
    simp only [Finset.mem_filter])
  have hSp : Fintype.card (SpareReflected T e n) = q n*(L n-5)*q n := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    ac_rfl
  have hPr : Fintype.card (SpareReflected T e n × Sites T e n) =
      q n * Twist.blocks n (q n) * (actual T e n).c.val * (L n-5) * q n := by
    rw [Fintype.card_congr (terminalEquiv T e n)]
    simp only [Fintype.card_prod,Fintype.card_fin]
    ac_rfl
  rw [hSp,hPr,Fintype.card_fin] at he
  let G := q n * Twist.blocks n (q n) * (actual T e n).c.val
  have hLost : q (n+1)-G*(L n-5)*q n=G*5*q n := by
    rw [actual_count_factor T e n]
    change G*L n*q n-G*(L n-5)*q n=G*5*q n
    have hh : G*(L n-5)*q n+G*5*q n=G*L n*q n := by
      calc
        _ = G*((L n-5)+5)*q n := by ring
        _ = _ := by rw [Nat.sub_add_cancel hl]
    omega
  rw [hLost] at he
  unfold failCount
  convert he using 1
  congr 1
  ext z
  simp only [Finset.mem_filter]
  rfl

theorem fail_terminal_fraction (n : Nat) (hl : 5≤L n) :
    failFraction (terminalCentral T e n) ≤ 5/(L n:ℝ)+2/(Scale.p (n+1):ℝ) := by
  let M := Twist.blocks n (q n) * (actual T e n).c.val
  let l := L n
  let r := q n
  let B := noncentralCount T e n
  let P := Scale.p (n+1)
  have hr : 0 < (r:ℝ) := by exact_mod_cast (angleAt T e n).pos
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have hP : 0 < (P:ℝ) := by exact_mod_cast Scale.p_pos (n+1)
  have hm : 0 < (M:ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (angleAt T e n).pos)
      (actual T e n).c.property
  have hN : (q (n+1):ℝ) = (r:ℝ)*(M:ℝ)*(l:ℝ)*(r:ℝ) := by
    rw [show q (n+1) = r*M*l*r by rw [actual_count_factor]; dsimp [M,r,l]; ac_rfl]
    push_cast
    rfl
  have hc : (failCount (terminalCentral T e n):ℝ) ≤ (r:ℝ)*M*5*r+r*(l-5:Nat)*r*B := by
    have h := fail_terminal_count T e n hl
    have he : failCount (terminalCentral T e n) ≤ r*M*5*r+r*(l-5)*r*B := by
      convert h using 1
      dsimp [M,r,l,B]
      ring
    exact_mod_cast he
  have hBc : (P:ℝ)*B ≤ 2*M := by
    have h := actual_central_complement_card T e n
    have hh : P*B ≤ 2*M := h.trans_eq
      (congrArg (2*·) (actual T e n).columns.symm)
    exact_mod_cast hh
  have hB : (B:ℝ) ≤ 2*M/P := by
    apply (le_div_iff₀ hP).mpr
    linarith [hBc]
  have hsub : ((l-5:Nat):ℝ) ≤ l := by exact_mod_cast (Nat.sub_le l 5)
  change (failCount (terminalCentral T e n):ℝ)/(q (n+1):ℝ) ≤ 5/(l:ℝ)+2/(P:ℝ)
  rw [hN,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (r:ℝ)*M*5*r+r*(l-5:Nat)*r*B := hc
    _ ≤ (r:ℝ)*M*5*r+r*l*r*(2*M/P) := by gcongr
    _ = _ := by field_simp
end
end ToralAbC.Nested.Descent.Shift.Paired.Native
