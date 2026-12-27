import NTNLocate

/-! E3 on the actual substitutions, with the floor convention. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Sizes
open Symbolic Feldman Window Slide
variable (S : Sizes) (h : (2*S.K)^2 = S.B) {p : ℕ}

theorem bandStart (p : ℕ) (child : Bool) (z : S.Row) (k : Fin (4*S.X)) :
    At S.old (firstTime p child) (S.beginRank h z k) (S.probe h p child z)
      (span S.old S.N (firstTime p child)*k.val) := by
  rw [← zero_add (span _ _ _ * _)]
  cases child
  · let e := finCongr (congrArg (S.J * ·) (S.equalWidth p))
    apply S.locate_band h (t := p^2) (v := 0) (j := S.startJ) (b := 0)
      (y := S.edgeTag h z) (A := 0)
      (fun i => e (finProdFinEquiv (S.startJ,finProdFinEquiv ((0 : Fin 2),i)))) _ _ k
    · intro i; simp [e,startJ]
    · intro i; simp only [common,Bool.false_eq_true,ite_false,sibling,e,finCongr_apply,
        Fin.cast_cast,Fin.cast_refl,id_eq,stay_at]
  · apply S.locate_band h (t := p) (v := 0) (j := S.startJ) (b := 0)
      (y := S.edgeTag h z) (A := 0) (fun i => place S.startJ (.inl i)) _ _ k
    · intro i;simp [place,pack,startJ]
    · intro i;exact S.weave_at _ _ _ _ (.inl i)

theorem begin_lt (z : S.Row) :
    (S.beginRank h z S.a₀).val < (S.beginRank h z S.a₁).val := by
  simp only [beginRank,fineRank,finProdFinEquiv_apply_val,a₀,a₁]
  omega

theorem cell_le (p : ℕ) (child : Bool) :
    span S.old S.N (firstTime p child) ≤ S.nextLength p/2 := by
  have ht : firstTime p child ≤ p^2 := by
    cases child
    · exact le_rfl
    · change p ≤ p^2;nlinarith
  have he : S.Y ≤ S.L := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) S.Xpos)
  have hw : 2*(S.Y*firstTime p child) ≤ width p S.L := by
    rw [width_eq,mul_assoc,mul_comm (p^2)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul he ht)
  have := hw.trans (Nat.le_mul_of_pos_left _ S.Jpos)
  change S.Y*firstTime p child ≤ (S.J*width p S.L)/2
  omega

theorem readable (hp : 2 ≤ p) (child : Bool) : Readable (S.common h p child) := by
  intro z w u m hu hend hm he
  let t := firstTime p child
  let C := span S.old S.N t
  let r := S.beginRank h w S.a₀
  have hs : 8 ≤ S.old := by unfold old;have := S.many;omega
  have ht : 0 < t := by unfold t firstTime;split <;> positivity
  have hc : 0 < C := Nat.mul_pos S.Ypos ht
  have hm' : C ≤ m := le_trans (S.cell_le p child) hm
  let x : S.pos p := ⟨u+C/2,by omega⟩
  obtain ⟨A,t',q,hx,hy,hf,ht',hreg,h0⟩ := S.covers h hp child z x w
  have eq (i : ℕ) (hi : i < C) : S.probe h p child z (u+i) = S.probe h p child w i := by
    have h₁ : u+i < S.nextLength p := by unfold nextLength;omega
    have h₂ : i < S.nextLength p := by omega
    rw [probe,probe,dite_eq_left h₁,dite_eq_left h₂,he _ (hi.trans_le hm') h₁ h₂]
  have hg : At S.old t r (S.probe h p child w) 0 := by
    simpa only [a₀,mul_zero] using S.bandStart h p child w S.a₀
  have hq : q = r := locate hs ht hf hg ht' hreg hx hy eq
  have hA := h0 hq
  have htime := hreg (le_of_eq (congrArg Fin.val hq))
  have huz : u < C := by
    change u+C/2 < A+span S.old S.N t' at hy
    rw [hA,htime,zero_add] at hy
    exact lt_of_le_of_lt (Nat.le_add_right _ _) hy
  have hr : S.beginRank h z S.a₀ = r := by
    have hg' : At S.old t (S.beginRank h z S.a₀) (S.probe h p child z) 0 := by
      simpa only [a₀,mul_zero] using S.bandStart h p child z S.a₀
    rw [hA,htime] at hf
    exact (locate hs ht hg' hf (u := 0) le_rfl (fun _ => rfl) (Nat.zero_le _)
      (by change 0+C/2 < 0+C;omega) (fun i _ => by rw [zero_add])).trans hq
  have hnext : At S.old t (S.beginRank h z S.a₁) (S.probe h p child z) C := by
    simpa only [a₁,mul_one] using S.bandStart h p child z S.a₁
  exact cross hs ht hg hnext (by rw [← hr];exact S.begin_lt h z) hu huz eq

theorem original_readable (u : Pos) (hp : 2 ≤ p) : Readable (S.original u p) := by
  intro z w i m hi he hm hmatch
  exact (S.initial u).readable (S.initial_size u) hp true (S.expand u z) (S.expand u w) i m hi he hm
    (fun l hl hi hj => (S.alphabet u).injective (hmatch l hl hi hj))

theorem odometer_readable (u : Pos) {p₀ : ℕ} (hp₀ : 2 ≤ p₀) (hp : 2 ≤ p) (child : Bool) :
    Readable (fun z : S.Row => fun i : S.pos p => fun j : Fin (S.baseLength u p₀) =>
      S.odometer u h p₀ p child z (finProdFinEquiv (i,j))) := by
  intro z w i m hi he hm hmatch
  apply S.readable h hp child z w i m hi he hm
  intro l hl hi hj
  apply S.original_inj u hp₀
  funext j
  simpa only [odometer_at] using congrFun (hmatch l hl hi hj) j

end ToralAbC.Nested.Sizes
