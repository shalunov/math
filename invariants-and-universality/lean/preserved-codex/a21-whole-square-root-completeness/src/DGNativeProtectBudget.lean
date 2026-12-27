import DGNativeProtectCount
import DGNativeCentralCount
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function Set Finset
open scoped Classical
noncomputable section

private theorem card_mask_prod {A B : Type} [Fintype A] [Fintype B]
    (P : A → B → Prop) (k : Nat)
    (h : ∀ a, (Finset.univ.filter (P a)).card ≤ k) :
    (Finset.univ.filter (fun z : A × B => P z.1 z.2)).card ≤ Fintype.card A*k := by
  let E : {z : A × B // P z.1 z.2} ≃ Σ a : A, {b : B // P a b} :=
    ⟨fun z => ⟨z.val.1,⟨z.val.2,z.property⟩⟩,
      fun z => ⟨(z.1,z.2.val),z.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  have hcard (a : A) : Fintype.card {b : B // P a b} = (Finset.univ.filter (P a)).card := by
    simp [Fintype.card_subtype]
  calc
    _ = Fintype.card {z : A × B // P z.1 z.2} := by simp [Fintype.card_subtype]
    _ = Fintype.card (Σ a : A, {b : B // P a b}) := Fintype.card_congr E
    _ = ∑ a : A, (Finset.univ.filter (P a)).card := by simp [Fintype.card_sigma,hcard]
    _ ≤ ∑ _ : A, k := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp [Nat.mul_comm]

theorem finite_protection_error {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (e : A × B ↪ C) (Bad : C → Prop) (k : Nat)
    (h : ∀ a, (Finset.univ.filter (fun b => Bad (e (a,b)))).card ≤ k) :
    (Finset.univ.filter Bad).card ≤ (Fintype.card C-Fintype.card (A×B))+Fintype.card A*k := by
  let S := Finset.univ.image e
  let E := Finset.univ.filter Bad
  have hS : S.card=Fintype.card (A×B) := by
    rw [Finset.card_image_of_injective _ e.injective,Finset.card_univ]
  have hs : (Finset.univ \ S).card = Fintype.card C-Fintype.card (A×B) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,hS]
  have he : E∩S = (Finset.univ.filter (fun z : A×B => Bad (e z))).image e := by
    ext b
    simp only [E,S,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact ⟨fun ⟨hb,a,ha⟩ => ⟨a,ha ▸ hb,ha⟩,fun ⟨a,ha,hb⟩ => ⟨hb ▸ ha,⟨a,hb⟩⟩⟩
  have hES : (E∩S).card ≤ Fintype.card A*k := by
    rw [he,Finset.card_image_of_injective _ e.injective]
    exact card_mask_prod (fun a b => Bad (e (a,b))) k h
  have hsub : E ⊆ (Finset.univ \ S) ∪ (E∩S) := by
    intro x hx
    by_cases h : x∈S
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <| by
    rw [hs]
    gcongr

abbrev ReflectedShell (M B C l : Nat) := Fin M × Fin B × Fin C × Fin (l-5)
def shellCoord {M B C l q : Nat} : ReflectedShell M B C l × Fin q ≃ ReflectedCopyIx M B C l q :=
  ⟨fun p => (p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2),
    fun p => ((p.1,p.2.1,p.2.2.1,p.2.2.2.1),p.2.2.2.2),
    by rintro ⟨⟨a,b,c,d⟩,e⟩; rfl,
    by rintro ⟨a,b,c,d,e⟩; rfl⟩

theorem reflected_protection_error {M B C l q : Nat}
    (rho : Fin M → Fin B → Nat) (hs : ∀ m d, rho m d ≤ q)
    (hl : 5 ≤ l) (Bad : Fin (M*B*C*l*q) → Prop) (k : Nat)
    (h : ∀ a : ReflectedShell M B C l, (Finset.univ.filter
      (fun b : Fin q => Bad (protectedEmbed rho hs (shellCoord (a,b))))).card ≤ k) :
    (Finset.univ.filter Bad).card ≤ M*B*C*5*q + M*B*C*(l-5)*k := by
  let emb : ReflectedShell M B C l × Fin q ↪ Fin (M*B*C*l*q) :=
    (shellCoord (M:=M) (B:=B) (C:=C) (l:=l) (q:=q)).toEmbedding.trans (protectedEmbed rho hs)
  have H := finite_protection_error emb Bad k h
  have hcard1 : Fintype.card (ReflectedShell M B C l) = M*B*C*(l-5) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    ac_rfl
  have hcard2 : Fintype.card (ReflectedShell M B C l × Fin q) = M*B*C*(l-5)*q := by
    rw [Fintype.card_prod,hcard1,Fintype.card_fin]
  rw [hcard1,hcard2,Fintype.card_fin] at H
  have hc : M*B*C*l*q - M*B*C*(l-5)*q = M*B*C*5*q := by
    have he : l-5+5=l := by omega
    have hf : M*B*C*(l-5)*q + M*B*C*5*q=M*B*C*l*q := by
      calc
        _ = M*B*C*(l-5+5)*q := by ring
        _ = _ := by rw [he]
    omega
  rwa [hc] at H
end
end ToralAbC.Nested.Descent.Shift.Paired.Native
