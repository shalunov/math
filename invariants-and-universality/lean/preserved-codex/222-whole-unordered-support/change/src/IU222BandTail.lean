import IU222Staggered
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}

variable {d : N M}

theorem high_part (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M)
    (b d i : N M) : HighBlock P X Y b d i r s ↔
    Part P X Y r s (baseAt b d i) d 1 (S 1) := by
  apply congr_read
  intro t z
  rw [digit_test_iff X r t b d i z,base_s]
  exact (part_test X r t _ _ (agreeCyl z)).symm

theorem part_le_one (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (m d : N M) : ¬ Part P X Y r s m d 1 1 := by
  rintro ⟨u,v,w,g,z⟩
  have q := ratio_unit (fun t => (cellDef p x y (Num.const _) (Num.const _) t).and
    (digitTests x (Num.const _) t)) (fun t => cellDef p x y (Num.const _) (Num.const _) t)
    (fun _ e => e.1) (z w (refl _))
  rw [one_mul,one_mul] at g
  exact nlt (.inr g) q

def ThreeBands (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M) (d : N M) :=
  EventuallyBand P X Y r s 0 d ∧ EventuallyBand P X Y r s 0 (twice d) ∧
    EventuallyBand P X Y r s d (twice d)

theorem neighbors (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : eight M < pow d) (h : Path P X Y r s) (z : ThreeBands P X Y r s d) :
    ∃ a, ∀ i, a ≤ i → (HighBlock P X Y 0 d i r s ↔ HighBlock P X Y 0 d (S i) r s) := by
  obtain ⟨a,v⟩ := z.1
  obtain ⟨c,t⟩ := every_pair z.2.1 z.2.2
  refine ⟨plus a c,fun i l => ?_⟩
  have e := ll (leP a c) l
  have u := v (S i) (ll e (.inr (next _)))
  rw [high_part,high_part,base_s]
  rw [base_s] at u
  exact band_lock w (h.2 _ d d) (part_le_one p x y _ _) (part_le_one p x y _ _)
    (v i e) u (t i (ll (leQ _ _) l))

theorem late_of_one (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (q : ∀ i, j ≤ i → (HighBlock P X Y 0 d i r s ↔ HighBlock P X Y 0 d (S i) r s))
    (l : j ≤ i) (g : HighBlock P X Y 0 d i r s) : Late P X Y 0 d r s := by
  refine ⟨i,fun m u => ?_⟩
  obtain ⟨b,rfl⟩ := IU821FO.apart u
  refine D.ind (r:=fun t => HighBlock P X Y 0 d (plus i t) r s) ?_ ?_ ?_ b
  · exact highD p x y _ _ ((Num.const _).add (Num.norm (V.root M))) (RV.const _) (RV.const _)
  · rwa [p0]
  intro k a
  rw [ps]
  exact (q _ (ll l (leP _ _))).mp a

end Likelihood
end IU222FO.Decode
