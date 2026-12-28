import IU13BCandidateBits

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

theorem dSat (M : ZFCModel.{0}) (φ : Formula) (o h t r : Nat) (a : Nat → Nat) :
    M.D (fun s => Sat M (s o) (Bit M (s h) (s t) (s r)) (s ∘ a) φ) := by
  induction φ generalizing o h t r a with
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | eq i j => exact D.equal M (a i) (a j)
  | mem i j => exact dBit M h t r (a i) (a j)
  | imp _ _ f g => exact (f o h t r a).imp (g o h t r a)
  | all φ ih =>
    simp only [Sat]
    apply D.every
    apply D.imp (D.atom M 0 (o+1))
    apply (ih (o+1) (h+1) (t+1) (r+1) (push 0 (fun i => a i + 1))).congr
    intro s
    have eq : s ∘ push 0 (fun i => a i + 1) = push (s 0) ((fun i => s (i+1)) ∘ a) := by
      funext j
      cases j <;> rfl
    rw [eq]

theorem family_sat (M : ZFCModel.{0}) (h t : M.obj) (φ : Formula) (a : Nat → M.obj) :
    Family M (fun i r => Sat M M.omega (Bit M h t r) (push i a) φ) := by
  let env := push M.omega (push h (push t a))
  let v := push 0 (fun j => j+5)
  obtain ⟨R,q⟩ := M.relate M.omega (M.power M.omega) env
    (fun s => Sat M (s 2) (Bit M (s 3) (s 4) (s 1)) (s ∘ v) φ) (by
      apply (dSat M φ 5 6 7 1 (push 0 (fun i => i+8))).congr
      intro u
      have eq : u ∘ push 0 (fun i => i+8) = push (u 0) (push (u 1) (fun i => u (i+5))) ∘ v := by
        funext j
        cases j <;> rfl
      rw [eq]
      exact Iff.rfl)
  refine ⟨R,q.1,?_⟩
  intro i r hi hr
  refine (q.2 _ _ hi hr).trans ?_
  change Sat M M.omega (Bit M h t r) (push i (push r env) ∘ v) φ ↔ _
  have eq : push i (push r env) ∘ v = push i a := by
    funext j
    cases j <;> rfl
  rw [eq]

theorem truth_borel (top : ∀ P, M.mem P T ↔ CantorOpen M P)
    (c : Generated M (M.power M.omega) T C) (p : Pairing M h) (ht : M.mem t M.omega)
    (φ : Formula) (a : Nat → M.obj) (ha : ∀ n, M.mem (a n) M.omega) :
    Event M C (fun r => Sat M M.omega (Bit M h t r) a φ) := by
  induction φ generalizing a with
  | bot => exact constant c.sigma False
  | eq i j => exact constant c.sigma (a i = a j)
  | mem i j => exact digit top c p ht (ha i) (ha j)
  | imp _ _ u v => exact (u a ha).imp (v a ha) c.sigma
  | all φ ih =>
    refine every_event c.sigma (family_sat M h t φ a) ?_
    exact fun i hi => ih (push i a) (by rintro (_|j); exact hi; exact ha j)

theorem decoded_sat (d : M.Rel M.omega M.omega R (Bit M h t r))
    (φ : Formula) (a : Nat → M.obj) (ha : ∀ n, M.mem (a n) M.omega) :
    Sat M M.omega (Bit M h t r) a φ ↔ Sat M M.omega (M.atPair R) a φ := by
  induction φ generalizing a with
  | bot => exact Iff.rfl
  | eq i j => exact Iff.rfl
  | mem i j => exact (d.2 _ _ (ha i) (ha j)).symm
  | imp _ _ u v => exact imp_congr (u a ha) (v a ha)
  | all φ ih =>
    rw [Sat,Sat]
    exact forall_congr' fun i => imp_congr_right fun hi =>
      ih (push i a) (by rintro (_|j); exact hi; exact ha j)

theorem truth_collapse (d : M.Rel M.omega M.omega R (Bit M h t r))
    (c : CollapseOf M M.omega R f T) (inj : M.InjOn f M.omega)
    (φ : Formula) (a : Nat → M.obj) (ha : ∀ n, M.mem (a n) M.omega) :
    Sat M M.omega (Bit M h t r) a φ ↔ Sat M T M.mem (M.app f ∘ a) φ :=
  (decoded_sat d φ a ha).trans (interpret c inj φ a ha)

end IU13B.ModelBT.Wadge.Projective.Candidate
