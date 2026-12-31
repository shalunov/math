import MartinLR.OrderBoxes
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Distribution
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Refines present)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}} {b B m r s t v x y E : Real M} {d e g i j n q w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
variable {f a : Fn M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open RR.Internal.Cubical (chartD)


theorem disjoint_size {P : N M → Real M → Prop} {H : Real M → Prop}
    (u : ChoiceDef M P) (a : Region M H) (b : ∀ i, Local n (P i))
    (e : ∀ i y, P i y → H y)
    (v : ∀ i j y, P i y → P j y → i = j) (l : N M) :
    sigma l (fun i => size (P i) n) ≤ size H n := by
  let G := fun (k : N M) (y : Real M) => ∃ i, i < k ∧ P i y
  have t : ChoiceDef M G := by
    intro Γ A I Y k y
    apply D.exN
    let i := Num.norm (V.last A)
    exact (i.lt k.up).and (u i y.up)
  have c (k) : Region M (G k) := fun y => t (Num.const k) y
  have q (k) : Local n (G k) := fun x y h ⟨i,z,f⟩ => ⟨i,z,b i x y h f⟩
  have j := size_inside u n
  have g : sigma l (fun i => size (P i) n) = size (G l) n := by
    apply D.ind (r:=fun l => sigma l (fun i => size (P i) n) = size (G l) n) _ _ _ l
    · let z := Num.norm (V.root M)
      exact (sigmaD z (FnV.fixed j)).eq ((FnV.fixed (size_inside t n)).call z)
    · rw [sigma0 j]
      exact (Card.value (Card.zero (P:=slice (G 0) n) (fun _ ⟨_,_,i,h,_⟩ => lt0 i h))).symm
    intro k ih
    rw [sigmaS j,ih]
    symm
    apply size_add (c k) (fun y => u (Num.const k) y) (q k)
    · exact fun y ⟨i,h,m⟩ f => ne_of_lt h (v i k y m f)
    intro y
    constructor
    · rintro ⟨i,h,m⟩
      rcases ltS.mp h with rfl|h
      · exact .inr m
      exact .inl ⟨i,h,m⟩
    rintro (⟨i,h,m⟩|f)
    · exact ⟨i,ltS.mpr (.inr h),m⟩
    exact ⟨k,next k,f⟩
  rw [g]
  exact size_mono (c l) a n (fun y ⟨i,_,m⟩ => e i y m)

theorem partsD (E b Z : Real M) (d n : N M) (x : Real M) (k : N M) :
    ChoiceDef M (fun i => Part E b Z (cp d i) n x k) := by
  intro Γ A I Y i y
  exact (agreeD (RV.const x) (pairD y) (Num.const k)).and
    (trialD E (RV.const b) (RV.const Z) ((Num.const d).cp i) (Num.const n) y)

theorem Encodes.masses (a : Encodes E) (p : Brackets f) (t : ev k ≤ n)
    (b x : Real M) (d l : N M) :
    sigma l (fun i => FirstJump.Majorants.Internal.mass E b (Chart.record f) (cp d i) n x k) ≤ pow n := by
  have u : ChoiceDef M (fun i => Part E b (Chart.record f) (cp d i) n x k) := partsD E b (Chart.record f) d n x k
  have h := disjoint_size u (stripR x k) (fun i => partL E b _ (cp d i) x t)
    (fun _ _ v => v.1) (fun _ _ _ v w => a.separate p v.2 w.2) l
  unfold FirstJump.Majorants.Internal.mass
  rw [Weighted.sigma_scale k (size_inside u n)]
  exact ll (stretch_mono _ h) (strip_cap x t)

end MartinLR.Distribution
