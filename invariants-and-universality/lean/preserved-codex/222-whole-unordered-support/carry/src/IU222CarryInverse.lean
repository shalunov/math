import IU222CarryBits
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {b d p q e j k : N M} {r s : Real M}
theorem bx_norm (a c : N M) : bool (bx a c) = bx a c := by
  unfold bx; split
  · exact bb _
  split <;> simp

theorem shear_bit (b d p q e : N M) (r : Real M) (k : N M) :
    bit (shear b d p q e r) k = output b d p q e r k := by
  have v : Inside (output b d p q e r) :=
    graph_exists (outputD (Num.const _) (Num.const _) (Num.const _)
      (Num.const _) (Num.const _) (RV.const _) (Num.norm (V.root _)))
  rw [shear,v.bit_tape]
  unfold output; dsimp only; split
  · exact bx_norm _ _
  exact bit_bool _ _

theorem shear_site (h : p < d) (b q e : N M) (r : Real M) (j : N M) :
    bit (shear b d p q e r) (site b d j p) =
    bx (bit r (site b d j p)) (delta b d p q e r j) := by
  simp only [shear_bit,output,block_site h,ite_true]

theorem off_site (h : k < d) (a : k ≠ p) (b q e : N M) (r : Real M) (j : N M) :
    bit (shear b d p q e r) (site b d j k) = bit r (site b d j k) := by
  have t : site b d j k ≠ site b d j p := fun l => a (cancel l)
  simp only [shear_bit,output,block_site h,ite_eq_right t]

theorem feed_same (l : q < d) (b p e : N M) (r : Real M) (j : N M) :
    feed b d p q (shear b d p q e r) j = feed b d p q r j := by
  unfold feed
  split
  · rfl
  next v => exact off_site l (Ne.symm v) _ _ _ _ _

theorem ripple_reverse (a y e c : N M) :
    ripple (bx a (bx y c)) y (bx e 1) c = ripple a y e c := by
  unfold ripple
  split
  · rfl
  next t =>
    have h : bx y c = 1 := by
      have z := bx_norm y c
      unfold IU823FO.bool at z; rw [ite_eq_right t] at z; exact z.symm
    rw [h]
    by_cases l : a = 0 <;> by_cases u : e = 0 <;> simp [bx,IU823FO.bool,l,u,nz]

theorem carry_reverse (h : p < d) (l : q < d) (b e : N M) (r : Real M) (j : N M) :
    carry b d p q (bx e 1) (shear b d p q e r) j = carry b d p q e r j := by
  apply D.ind (r:=fun j => carry b d p q (bx e 1) (shear b d p q e r) j =
    carry b d p q e r j) _ _ _ j
  · let i := Num.norm (V.root M)
    exact (carryD (Num.const _) (Num.const _) (Num.const _) (Num.const _) (Num.const _)
      (RV.const _) i).eq (carryD (Num.const _) (Num.const _) (Num.const _) (Num.const _)
        (Num.const _) (RV.const _) i)
  · rw [carry_zero,carry_zero]
  · intro i ih
    rw [carry_s,carry_s,ih,feed_same l,shear_site h,delta,ripple_reverse]

theorem shear_reverse (h : p < d) (l : q < d) (b e : N M) (r : Real M) :
    shear b d p q (bx e 1) (shear b d p q e r) = r := by
  apply Real.by_bit
  intro k
  rw [shear_bit,output]
  split
  · next t =>
      rw [delta,feed_same l,carry_reverse h l,shear_bit,output]
      rw [ite_eq_left t,delta,bxlaw,bit_bool]
  next t =>
    rw [shear_bit,output]
    rw [ite_eq_right t]

theorem shear_degree (h : p < d) (l : q < d) (b e : N M) (x r : Real M) :
    degree (join x r) = degree (join x (shear b d p q e r)) := by
  have v := llt (zle p) h
  have a := shear_le b d p q (bx e 1) (shear b d p q e r) v
  rw [shear_reverse h l] at a
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (a.trans (join_r _ _)),
    join_le (join_l _ _) ((shear_le b d p q e r v).trans (join_r _ _))⟩

theorem feed_move (l : q < d) (a : Agree r s (baseAt b d j)) (v : k < j) (p : N M) :
    feed b d p q r k = feed b d p q s k := by
  unfold feed; rw [a _ (before l _ v)]

theorem carry_move (h : p < d) (l : q < d) (a : Agree r s (baseAt b d j)) (e : N M) :
    carry b d p q e r j = carry b d p q e s j := by
  revert a
  apply D.ind (r:=fun i => Agree r s (baseAt b d i) →
    carry b d p q e r i = carry b d p q e s i) _ _ _ j
  · let i := Num.norm (V.root M)
    exact (agreeD (RV.const _) (RV.const _) (baseD (Num.const _) (Num.const _) i)).imp
      ((carryD (Num.const _) (Num.const _) (Num.const _) (Num.const _) (Num.const _)
        (RV.const _) i).eq (carryD (Num.const _) (Num.const _) (Num.const _) (Num.const _)
          (Num.const _) (RV.const _) i))
  · intro _; rw [carry_zero,carry_zero]
  · intro i ih w
    rw [carry_s,carry_s,ih (w.mono (base_mono _ _ (.inr (next _)))),
      feed_move l w (next i),w _ (site_lt h _ _)]

theorem shear_move (h : p < d) (l : q < d) (a : Agree r s (baseAt b d j)) (e : N M) :
    Agree (shear b d p q e r) (shear b d p q e s) (baseAt b d j) := by
  intro k v
  simp only [shear_bit,output,a k v]
  split
  · next t =>
      have u : block b d k < j := by
        apply (split_lt _ _).resolve_right
        intro g
        exact nlt (ll (base_mono _ _ g) (leP _ _)) (t ▸ v : site b d (block b d k) p < _)
      rw [delta,delta,feed_move l a u,carry_move h l (a.mono (base_mono _ _ (.inr u)))]
  rfl

theorem shear_agree (h : p < d) (l : q < d) (b e j : N M) (r s : Real M) :
    Agree (shear b d p q e r) (shear b d p q e s) (baseAt b d j) ↔
    Agree r s (baseAt b d j) := by
  refine ⟨fun a => ?_,fun a => shear_move h l a _⟩
  have t := shear_move h l a (bx e 1)
  rwa [shear_reverse h l,shear_reverse h l] at t

end IU222FO.Decode
