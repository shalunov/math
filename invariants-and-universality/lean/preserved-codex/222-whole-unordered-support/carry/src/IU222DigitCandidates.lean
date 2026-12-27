import IU222CarryReadings
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M} {d u : N M} {f : Fn M}

def candidate (s : Real M) (o d j u : N M) :=
  install (Cyl s (baseAt o d j)) (unword u)

theorem candidate_head (s : Real M) (o d j u : N M) :
    Agree (candidate s o d j u) s (baseAt o d j) :=
  cyl_agree (install_head ⟨s,rfl⟩ (unword u))

theorem candidate_digit (s : Real M) (o j : N M) (v : Level d u) :
    digitWord o d j (candidate s o d j u) = u := by
  have h := install_tail (k:=baseAt o d j) (w:=Cyl s (baseAt o d j)) ⟨s,rfl⟩ (unword u)
  have m : letters o d j (candidate s o d j u) = unword u := by
    apply Real.by_bit
    intro i
    have g := congrArg (fun r => bit r i) h
    change bit (residual _ _) _ = _ at g
    rw [residual_bit] at g
    rw [letters_bit]; exact g
  rw [digitWord,m]
  obtain ⟨r,rfl⟩ := v
  exact cyl_eq (rev (agreeCyl (unword_cyl _)))

theorem chart_level (h : Chart d f) {i : N M} (v : i < pow d) : Level d (f i) :=
  h.2.has v

def digitReading (P : Real M → Prop) (X Y : Real M → Real M)
    (o d j u : N M) (r : Real M) :=
  Reading P X Y (digitTest X) (digitQuery o d j u) (Cyl (X r) (baseAt o d j)) r

theorem candidate_read (P : Real M → Prop) (X Y : Real M → Real M) (o j : N M)
    (v : Level d u) (r : Real M) :
    BranchCut P X Y o d j r (candidate (X r) o d j u) =
      digitReading P X Y o d j u r := by
  rw [BranchCut,candidate_digit _ _ _ v,cyl_eq (candidate_head _ _ _ _ _)]
  rfl

theorem updates_slot {r : Real M} (g : Updates P X Y Z W r) (p : P r)
    (o j : N M) (h : Level d u) :
    let i := readIndex Y Z r
    let w := Cyl (X r) (baseAt o d j)
    let v := Cyl (candidate (X r) o d j u) (baseAt o d (S j))
    let R := Reading P X Y (BothTests (Indexed Y Z) (digitTest X))
      (cp i (digitQuery o d j u)) w r
    ProductBounds (digitReading P X Y o d j u r) (Reading P X Y (Indexed Y Z) i v r) R ∧
    ProductBounds (Reading P X Y (Indexed Y Z) i w r) (digitReading P X W o d j u r) R := by
  have e := g o d j _ _ p rfl (candidate_head (X r) o d j u)
  simp only [candidate_digit _ _ _ h,cyl_eq (candidate_head (X r) o d j u)] at e
  exact e

end IU222FO.Decode
