import IUTreeFamily

/-! Finite equipartitions and the literal equal-run Feldman patterns. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Symbolic

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    [DecidableEq Y] [DecidableEq Z]

def Flat (f : X → Y) :=
  ∀ y : Y, Fintype.card {x // f x = y} * Fintype.card Y = Fintype.card X

theorem flat_of_perms {f : X → Y}
    (h : ∀ y z : Y, ∃ p : Perm X, ∀ x, f (p x) = z ↔ f x = y) : Flat f := by
  intro y
  have he (z : Y) : Fintype.card {x // f x = z} = Fintype.card {x // f x = y} := by
    obtain ⟨p,hp⟩ := h y z
    exact (Fintype.card_congr (Equiv.subtypeEquiv p (fun x => (hp x).symm))).symm
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at hc
  calc
    _ = ∑ _ : Y, Fintype.card {x // f x = y} := by simp [mul_comm]
    _ = ∑ z : Y, Fintype.card {x // f x = z} := Finset.sum_congr rfl fun z _ => (he z).symm
    _ = _ := hc

theorem Flat.reindex {f : X → Y} (h : Flat f) (p : I ≃ X) : Flat (fun i => f (p i)) := by
  intro y
  rw [Fintype.card_congr (Equiv.subtypeEquiv p (p := fun i => f (p i) = y)
      (q := fun x => f x = y) (fun _ => Iff.rfl)), Fintype.card_congr p]
  exact h y

theorem Flat.rename {f : X → Y} (h : Flat f) (p : Y ≃ Z) : Flat (fun x => p (f x)) := by
  intro z
  have he : {x // p (f x) = z} ≃ {x // f x = p.symm z} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => p.eq_symm_apply.symm)
  rw [Fintype.card_congr he,← Fintype.card_congr p]
  exact h _

theorem flat_rows {f : I → X → Y} (h : ∀ i, Flat (f i)) :
    Flat (fun p : I × X => f p.1 p.2) := by
  intro y
  let e : {p : I × X // f p.1 p.2 = y} ≃ Σ i : I, {x : X // f i x = y} :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property⟩,fun p => ⟨(p.1,p.2.val),p.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sigma,Finset.sum_mul,Fintype.card_prod]
  simp only [fun i => h i y,Finset.sum_const,Finset.card_univ,smul_eq_mul]

/-- Product refinement with independently indexed refinements in each old slot. -/
theorem flat_refine {f : I → Y} {g : I → X → Z} (hf : Flat f) (hg : ∀ i, Flat (g i)) :
    Flat (fun p : I × X => (f p.1,g p.1 p.2)) := by
  rintro ⟨y,z⟩
  let e : {p : I × X // (f p.1,g p.1 p.2) = (y,z)} ≃
      Σ i : {i // f i = y}, {x // g i.val x = z} :=
    ⟨fun p => ⟨⟨p.val.1,congrArg Prod.fst p.property⟩,p.val.2,congrArg Prod.snd p.property⟩,
     fun p => ⟨(p.1.val,p.2.val),Prod.ext p.1.property p.2.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sigma,Fintype.card_prod,Fintype.card_prod,
    mul_comm (Fintype.card Y),← mul_assoc,Finset.sum_mul]
  simp only [fun i => hg i z,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [mul_right_comm,hf y]

theorem Flat.drop {f : X → Y} (h : Flat f) (I : Type) [Fintype I] :
    Flat (fun p : X × I => f p.1) :=
  (flat_rows (f := fun _ : I => f) (fun _ => h)).reindex (Equiv.prodComm _ _)

theorem Flat.surj {f : X → Y} [Nonempty X] (h : Flat f) : Surjective f := by
  intro y
  have h' : 0 < Fintype.card {x // f x = y} * Fintype.card Y := (h y).symm ▸ Fintype.card_pos
  obtain ⟨x,hx⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right h')
  exact ⟨x,hx⟩

variable [DecidableEq I]
theorem flat_digit (i : I) : Flat (fun x : I → Y => x i) := by
  apply flat_of_perms
  intro y z
  refine ⟨Equiv.piCongrRight (fun _ => Equiv.swap y z),fun x => ?_⟩
  change Equiv.swap y z (x i) = z ↔ _
  rw [← Equiv.eq_symm_apply]
  simp

theorem flat_two_digits {i j : I} (h : i ≠ j) :
    Flat (fun x : I → Y => (x i,x j)) := by
  apply flat_of_perms
  rintro ⟨a,b⟩ ⟨c,d⟩
  let p (l : I) := if l = i then Equiv.swap a c else Equiv.swap b d
  refine ⟨Equiv.piCongrRight p,fun x => ?_⟩
  change (p i (x i),p j (x j)) = (c,d) ↔ _
  simp only [p,ite_true,ite_eq_right h.symm,Prod.mk.injEq]
  exact and_congr (by rw [← Equiv.eq_symm_apply]; simp)
    (by rw [← Equiv.eq_symm_apply]; simp)

namespace Feldman

/-- Pattern index r is zero based, corresponding to k=r+1 in §2.4. -/
def scale (r : ℕ) := 2*(r+1)
def digits (M : ℕ) := 2*M+3
def span (s M T : ℕ) := s^(digits M)*T
def exponent {M : ℕ} (r : Fin M) : Fin (digits M) := ⟨scale r.val,by unfold digits scale; omega⟩
def unpack {s M T : ℕ} : Fin (span s M T) ≃ (Fin (digits M) → Fin s) × Fin T :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finFunctionFinEquiv.symm (Equiv.refl _))
def pattern {s M T : ℕ} (r : Fin M) (i : Fin (span s M T)) := (unpack i).1 (exponent r)

variable {s M T : ℕ}
theorem formula (r : Fin M) (i : Fin (span s M T)) :
    (pattern r i).val = i.val / (T*s^(2*(r.val+1))) % s := by
  rw [← Nat.div_div_eq_div_mul]
  rfl

theorem marginal (r : Fin M) : Flat (pattern (s := s) (T := T) r) :=
  ((flat_digit (Y := Fin s) (exponent r)).drop (Fin T)).reindex unpack

theorem joint {r t : Fin M} (h : r ≠ t) :
    Flat (fun i : Fin (span s M T) => (pattern r i,pattern t i)) := by
  have hn : exponent r ≠ exponent t := by
    intro he
    have hd := congrArg Fin.val he
    change 2*(r.val+1) = 2*(t.val+1) at hd
    omega
  exact ((flat_two_digits (Y := Fin s) hn).drop (Fin T)).reindex unpack

/-- The count from Lemma 15(3) samples once per minimal run of T*s² copies. -/
def compressed {s M : ℕ} (r : Fin M) (i : Fin (s^(2*M+1))) :=
  (finFunctionFinEquiv.symm i) ⟨2*r.val,by omega⟩
theorem compressed_joint {r t : Fin M} (h : r ≠ t) :
    Flat (fun i : Fin (s^(2*M+1)) => (compressed r i,compressed t i)) := by
  have hn : (⟨2*r.val,by omega⟩ : Fin (2*M+1)) ≠ ⟨2*t.val,by omega⟩ := by
    intro he
    have hd : 2*r.val = 2*t.val := congrArg Fin.val he
    omega
  exact (flat_two_digits (Y := Fin s) hn).reindex finFunctionFinEquiv.symm

end Feldman
end ToralAbC.Symbolic
