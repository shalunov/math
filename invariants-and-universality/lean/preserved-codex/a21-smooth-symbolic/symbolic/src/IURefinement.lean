import IUUniformBook

/-! Exact substitution counts at the two scales of Proposition 60(3).
The pair of fine labels is counted *within* each old pair occurrence.
No independence hypothesis on the substitution letters is made. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Symbolic
namespace Refinement

variable {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z]

theorem refine_pair {f g : I → Y} {u v : I → X → Z}
    (h : Flat fun i => (f i,g i)) (hu : ∀ i, Flat fun x => (u i x,v i x)) :
    Flat fun p : I × X => ((f p.1,u p.1 p.2),(g p.1,v p.1 p.2)) :=
  (flat_refine h hu).rename (Equiv.prodProdProdComm _ _ _ _)

theorem flat_perm (e : X ≃ Y) : Flat e := by
  apply flat_of_perms
  intro y z
  refine ⟨(e.trans (Equiv.swap y z)).trans e.symm,fun x => ?_⟩
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [← Equiv.eq_symm_apply]; simp

variable {h s M D : ℕ}

/-- One-based enumeration within h² consecutive copies of a coarse symbol.
Every earlier complete group of h² copies contributes zero to the two residues. -/
def address (k : Fin (h*h)) := finProdFinEquiv.symm (finRotate (h*h) k)

def tuple (d : ℕ) (k : Fin (h*h)) : Fin h :=
  if d % 2 = 0 then (address k).2 else (address k).1

theorem rotate_val {m : ℕ} (i : Fin m) : (finRotate m i).val = (i.val+1)%m := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [finRotate_apply,Fin.val_add_one]
    split_ifs with e
    · rw [e,Fin.val_last,Nat.mod_self]
    · have he : i.val ≠ m := fun hh => e (Fin.ext hh)
      rw [Nat.mod_eq_of_lt (by omega)]

theorem tuple_formula (d : ℕ) (k : Fin (h*h)) (earlier : ℕ) :
    let m := k.val+1 + earlier*(h*h)
    (tuple d k).val = if d%2=0 then m%h else (m/h)%h := by
  dsimp only
  unfold tuple
  split_ifs
  · change (finRotate (h*h) k).val % h = _
    rw [rotate_val,Nat.mod_mul_right_mod,← Nat.mod_mul_right_mod _ h h,
      ← Nat.mod_mul_right_mod (k.val+1+_) h h,Nat.add_mul_mod_self_right]
  · change (finRotate (h*h) k).val / h = _
    rw [rotate_val,← Nat.mod_mul_right_div_self,Nat.add_mul_mod_self_right]

theorem tuple_joint {d e : ℕ} (hn : d%2 ≠ e%2) :
    Flat fun k : Fin (h*h) => (tuple d k, tuple e k) := by
  let p : Fin (h*h) ≃ Fin h × Fin h := (finRotate (h*h)).trans finProdFinEquiv.symm
  by_cases hd : d%2 = 0
  · have he : e%2 ≠ 0 := by omega
    simp only [tuple,ite_eq_left hd,ite_eq_right he]
    exact flat_perm (p.trans (Equiv.prodComm _ _))
  · have he : e%2 = 0 := by omega
    simp only [tuple,ite_eq_left he,ite_eq_right hd]
    exact flat_perm p

theorem tuple_flat (d : ℕ) : Flat (tuple (h := h) d) := by
  let p : Fin (h*h) ≃ Fin h × Fin h := (finRotate (h*h)).trans finProdFinEquiv.symm
  change Flat (fun k : Fin (h*h) => tuple d k)
  have h0 := (flat_perm (Equiv.refl (Fin h))).drop (Fin h)
  by_cases hd : d%2 = 0
  · simp only [tuple,ite_eq_left hd]
    exact h0.reindex (p.trans (Equiv.prodComm _ _))
  · simp only [tuple,ite_eq_right hd]
    exact h0.reindex p

theorem cyclic {d : Fin D} (hD : Even D) : d.val%2 ≠ (finRotate D d).val%2 := by
  obtain ⟨p,hp⟩ := hD
  rw [rotate_val]
  by_cases he : d.val+1 = D
  · rw [he,Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega : d.val+1 < D)];omega

open Feldman

/-- At the compressed scale T₂ s², a substituted letter is the old class, the
orbit tuple and the concrete Feldman digit. -/
def finer (f : I → Y) (d : ℕ) (r : I → Fin (h*h) → Fin M)
    (p : I × (Fin (h*h) × Fin (s^(2*M+1)))) :=
  (f p.1,tuple d p.2.1,compressed (r p.1 p.2.1) p.2.2)

theorem joint_substitution {f g : I → Y} {d e : ℕ}
    {r t : I → Fin (h*h) → Fin M}
    (hf : Flat fun i => (f i,g i)) (hd : d%2 ≠ e%2)
    (hr : ∀ i k, r i k ≠ t i k) :
    Flat fun p => (finer (s := s) f d r p, finer g e t p) := by
  apply refine_pair (X := Fin (h*h) × Fin (s^(2*M+1)))
    (u := fun i p => (tuple d p.1,compressed (r i p.1) p.2))
    (v := fun i p => (tuple e p.1,compressed (t i p.1) p.2)) hf
  intro i
  apply refine_pair (X := Fin (s^(2*M+1))) (u := fun k => compressed (r i k))
    (v := fun k => compressed (t i k)) (tuple_joint hd)
  intro k
  exact compressed_joint (hr i k)

def full (f : I → Y) (d : ℕ) (r : I → Fin (h*h) → Fin M)
    {T : ℕ} (p : I × (Fin (h*h) × Fin (span s M T))) :=
  (f p.1,tuple d p.2.1,pattern (r p.1 p.2.1) p.2.2)

theorem joint_full {T : ℕ} {f g : I → Y} {d e : ℕ}
    {r t : I → Fin (h*h) → Fin M}
    (hf : Flat fun i => (f i,g i)) (hd : d%2 ≠ e%2)
    (hr : ∀ i k, r i k ≠ t i k) :
    Flat fun p => (full (s := s) (T := T) f d r p,full g e t p) := by
  apply refine_pair (X := Fin (h*h) × Fin (span s M T))
    (u := fun i p => (tuple d p.1,pattern (r i p.1) p.2))
    (v := fun i p => (tuple e p.1,pattern (t i p.1) p.2)) hf
  intro i
  apply refine_pair (X := Fin (span s M T)) (u := fun k => pattern (r i k))
    (v := fun k => pattern (t i k)) (tuple_joint hd)
  intro k
  exact joint (hr i k)

theorem marginal_full {T : ℕ} {f : I → Y} (hf : Flat f) (d : ℕ)
    (r : I → Fin (h*h) → Fin M) : Flat (full (s := s) (T := T) f d r) := by
  apply flat_refine (X := Fin (h*h) × Fin (span s M T))
    (g := fun i p => (tuple d p.1,pattern (r i p.1) p.2)) hf
  intro i
  apply flat_refine (X := Fin (span s M T)) (g := fun k => pattern (r i k)) (tuple_flat d)
  intro k
  exact marginal (r i k)

/-- Relettering the refined alphabet and reversing the common time order
preserve the joint count, including for skew diagonal translates. -/
theorem skew {f g : I → Y} {u v : Perm I} (h : Flat fun i => (f i,g i))
    (σ τ : Y ≃ Z) (hu : u = v) :
    Flat fun i => (σ (f (u i)),τ (g (v i))) := by
  subst v
  exact (h.reindex u).rename (Equiv.prodCongr σ τ)

end Refinement
end ToralAbC.Symbolic
