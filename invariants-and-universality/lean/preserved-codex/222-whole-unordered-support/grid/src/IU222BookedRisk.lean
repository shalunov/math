import IU222GridRisk
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

def allowance (n q c : N M) :=
  plus (weighted (cubeScale n) (plus (weighted (four M) q) c))
    (twice (plus (cubeScale n) n))

theorem risk_total (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (u : Indices M B) (v : four M ≤ z) (l : m < z)
    (b : ∀ i, B i r ≤ z) (e : ∀ j, normalized P X Y o d g z j r)
    (a₀ : ∀ i, i < pow d → tally (Realized P X Y o d (g i) z B) m r ≤ weighted c (Decode.square z))
    (a₁ : ∀ i, i < pow d → tally (Penalty P X Y o d (g i) z B) m r ≤ weighted q (cubeScale z)) :
    tally (booked P X Y o d g z) m r ≤ weighted (allowance (pow d) q c) (Decode.square z) := by
  let F := fun j i => coldStrain P X Y o d z B r (g i) j
  have D₀ : ZII F := fun _ _ _ _ j i =>
    coldStrainD p x y o d z u r ((FnV.fixed w.1).call i) j
  have d₀ : Indices M (booked P X Y o d g z) := fun i r => bookedD p x y o w (Num.const _) i r
  have t : ZI (fun j => num (booked P X Y o d g z j r)) := fun _ _ _ i => ZV.nat (d₀ i (RV.const _))
  let A := num (Decode.square (pow d))
  let L := plus (cubeScale (pow d)) (pow d)
  have h := sumLe (n:=m) t (((ziC A).mul (D₀.across (pow d))).add (ziC (2*num L*num z)))
    (fun j _ => risk_bound p x y w u (b j) (e j))
  rw [sumAdd _ ((ziC A).mul (D₀.across (pow d))) (ziC _),sumMul _ (D₀.across (pow d)),sumC] at h
  have a := mul_le_mul_of_nonneg_left (cold_family p x y w u v a₀ a₁)
    (nn (Decode.square (pow d)))
  have k := mul_le_mul_of_nonneg_left (nle.mpr (.inr l)) (mul_nonneg (nn L) (nn z))
  apply nle.mp
  rw [tally_cast d₀]
  have j : num (four M) = 4 := by simp only [four,twice,nadd,n1]; grind
  unfold A F at h
  unfold L at h k
  simp only [allowance,twice,nadd,nweight,j,nCube,Decode.square] at h k a ⊢
  grind

def RiskBound (P : Real M → Prop) (X Y : Real M → Real M) (o d : N M) (g : Fn M)
    (r : Real M) :=
  ∃ q, ∀ m z, m < z → four M ≤ z →
    tally (booked P X Y o d g z) m r ≤ weighted q (Decode.square z)

theorem risk_of_paid (y : Chart k f) (v : n ≤ pow k) (t : Indices M J₀)
    (w : Chart d g) (l : Indices M L) (e : Paid k f G E n J₀ o d L s r)
    (h : Ceiling k f G E n J₀ o d L s r q) (a : Safe E r) (u : i < n)
    (b : Normal (Domain k f n E) (residual k) (picked k f G J₀) o d g (install (f i) r)) :
    RiskBound (Domain k f n E) (residual k) (picked k f G J₀) o d g (install (f i) r) := by
  have p : Domain k f n E (install (f i) r) := by
    rw [Domain,(chart_install y (tll u v) r).1,(chart_install y (tll u v) r).2]
    exact ⟨u,a⟩
  have D₀ : Bank M (guide k f G E n J₀ o d L s) := guideD y G E n t o d l s
  obtain ⟨c,x⟩ := uniform_debit (domainD y n E) (residualD k) (pickedD y G t) o w
    D₀ (guide_smooth y G E n t o d L s) (r:=install (f i) r)
    (fun a v => (e.1.2 i u a v).1)
  exact ⟨allowance (pow d) q c,fun m z j h₀ =>
    risk_total (domainD y n E) (residualD k) (pickedD y G t) w (D₀.row z) h₀ j
      (fun i => guide_range y G E n t o d L s z i _) (b p z)
      (fun i l => x i l m z j) (fun _ l => h _ u _ (w.2.has l) m z j)⟩

end Stopping
end IU222FO.Decode
