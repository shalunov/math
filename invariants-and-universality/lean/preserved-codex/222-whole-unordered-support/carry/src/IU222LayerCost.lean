import IU222ChargePartition
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {J : Real M → N M} {P Q R : Real M → Prop} {n : N M}

def layers (J : Real M → N M) (n : N M) : Charge M :=
  fun P k => iter 0 (fun i z => plus z (units (fun r => P r ∧ i < J r) k)) n

theorem layer_map (A : Ctx M Γ) : A.up.up.up.up.up.Map A.up.up.up
    (fun t => (((t.1.1.1.1.1,t.1.1.2),t.1.2),t.2)) := by
  rintro f (rfl|⟨g,h,rfl⟩)
  · exact .inl rfl
  rcases h with rfl|⟨g,h,rfl⟩
  · exact .inr ⟨_,.inl rfl,rfl⟩
  rcases h with rfl|⟨g,h,rfl⟩
  · exact .inr ⟨_,.inr ⟨_,.inl rfl,rfl⟩,rfl⟩
  exact .inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,h,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem layersD (j : IndexD M J) {P : Γ → Real M → Prop} {n k : Γ → N M}
    (a : Num A n) (b : Num A k)
    (p : D A.up.up.up (fun t => P t.1.1.1 (view M t.2))) :
    Num A (fun t => layers J (n t) (P t) (k t)) := by
  apply Num.iter (s:=fun t i z => plus z (units (fun r => P t r ∧ i < J r) (k t)))
    (Num.const _) a
  let i := (Num.norm (V.last A)).up
  let z := Num.norm (V.last A.up)
  let r := RV.view (V.last A.up.up.up.up)
  exact z.add (unitsD (P:=fun t r => P t.1.1 r ∧ asN M t.1.2 < J r) b.up.up
    (by
      have e := p.pull (layer_map A)
      exact e.and (i.up.up.up.lt (j r))))

theorem layer_step (j : IndexD M J) (p : Region M P) (k : N M) :
    Step (fun i z => plus z (units (fun r => P r ∧ i < J r) k)) := by
  intro Γ A i z a b
  let r := RV.view (V.last A.up.up)
  exact b.add (unitsD (P:=fun t r => P r ∧ i t < J r) (Num.const _)
    ((p r).and (a.up.up.up.lt (j r))))

theorem layer_zero (j : IndexD M J) (p : Region M P) (k : N M) :
    layers J 0 P k = 0 := iter_zero _ (layer_step j p k)

theorem layer_s (j : IndexD M J) (p : Region M P) (n k : N M) :
    layers J (S n) P k = plus (layers J n P k) (units (fun r => P r ∧ n < J r) k) :=
  iter_succ _ (layer_step j p k) _

end IU222FO.Decode
