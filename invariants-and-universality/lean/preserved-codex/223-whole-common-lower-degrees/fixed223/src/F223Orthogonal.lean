import F223Walsh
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
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}

def Polarity (n : N M) (x y : Real M) (w : N M) := sign n w x ↔ sign n w y

theorem polarityD {i : Γ → N M} {r s : Γ → Real M} (n : N M)
    (a : Num A i) (b : RV A r) (c : RV A s) :
    D A (fun t => Polarity n (r t) (s t) (i t)) :=
  (signD n a b).iff (signD n a c)

theorem polarity_flip (h : i₀ < n) (k : bit x i₀ ≠ bit y i₀) (w : N M) :
    Polarity n x y (twist n i₀ w) ↔ ¬Polarity n x y w := by
  rcases bit_cases x i₀ with u|u <;> rcases bit_cases y i₀ with v|v
  · exact (k (u.trans v.symm)).elim
  · rw [Polarity,Polarity,twist_sign h w v,twist_zero w u]
    by_cases a : sign n w x <;> by_cases b : sign n w y <;> simp [a,b]
  · rw [Polarity,Polarity,twist_sign h w u,twist_zero w v]
    by_cases a : sign n w x <;> by_cases b : sign n w y <;> simp [a,b]
  exact (k (u.trans v.symm)).elim

def side (X P : N M → Prop) (a : Prop) (w : N M) := X w ∧ (P w ↔ a)

theorem sideD {A' : Prop} (x : LocalPred M X) (y : LocalPred M Y') :
    LocalPred M (side X Y' A') := by
  intro Γ A i t
  by_cases a : A'
  · exact ((x t).and (y t)).congr (fun _ => by simp [side,a])
  exact ((x t).and (y t).neg).congr (fun _ => by simp [side,a])

theorem side_card (x : LocalPred M X) (e : Bounded X) (y : LocalPred M Y') (a : Prop) :
    IU821FO.Card (side X Y' a) (count (side X Y' a)) := by
  obtain ⟨t,k⟩ := e
  exact counted (sideD x y) ⟨t,fun _ h => k _ h.1⟩

theorem balanced {B : N M → Prop} (a : LocalPred M X) (b : Bounded X) (d : LocalPred M B)
    (g : Inside f) (z : ∀ i, X i → X (f i))
    (e : ∀ i j, X i → X j → f i = f j → i = j)
    (h : ∀ i, X i → (B (f i) ↔ ¬B i)) :
    count (side X B True) = count (side X B False) := by
  have s := side_card a b d True
  have t := side_card a b d False
  apply anti
  · apply s.le t g _ (fun i j u v => e i j u.1 v.1)
    exact fun i u => ⟨z i u.1,⟨fun p => (h i u.1).mp p (u.2.mpr trivial),False.elim⟩⟩
  apply t.le s g _ (fun i j u v => e i j u.1 v.1)
  exact fun i u => ⟨z i u.1,⟨fun _ => trivial,fun _ => (h i u.1).mpr u.2.mp⟩⟩

theorem pure_sign {B : N M → Prop} (h : IU821FO.Card X m) (v : ∀ i, X i → B i) :
    count (side X B True) = m ∧ count (side X B False) = 0 := by
  have e : side X B True = X := by
    funext i
    exact propext ⟨And.left,fun t => ⟨t,⟨fun _ => trivial,fun _ => v i t⟩⟩⟩
  rw [e]
  exact ⟨h.value,(IU821FO.Card.zero (P:=side X B False) (fun i t => t.2.mp (v i t.1))).value⟩

/-- Finite orthogonality for every pair of actual internal reals. -/
theorem orthogonal (n : N M) (x y : Real M) :
    count (side (Level n) (Polarity n x y) True) =
      plus (count (side (Level n) (Polarity n x y) False)) (if Agree x y n then pow n else 0) := by
  by_cases e : Agree x y n
  · obtain ⟨p,q⟩ := pure_sign (B:=Polarity n x y) (level_count n) (fun i _ => sign_agree e i)
    rw [p,q,ite_eq_left e,zp]
  rw [ite_eq_right e,p0]
  obtain ⟨i,h⟩ := not_forall.mp e
  have u : i < n := byContradiction (fun j => h fun a => (j a).elim)
  exact balanced (fun i => levelD (Num.const _) i) (level_count n).bounded
    (fun i => polarityD n i (RV.const _) (RV.const _)) (twist_in n i)
    (fun j _ => ⟨_,rfl⟩) (fun _ _ a b => twist_inj a b)
    (fun w _ => polarity_flip u (fun p => h (fun _ => p)) w)

end IU223FO.Fixed
