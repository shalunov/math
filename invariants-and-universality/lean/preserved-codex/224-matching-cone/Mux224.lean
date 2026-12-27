import ForwardModel224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 580000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}
variable {n k l : N M} {D Δ Z : M.obj}

/-- Starting at the last fiber index, odd sites descend one level.
    An even site fixes the answer and the final row takes all remaining bits. -/
def advance (_ p : N M) :=
  if lo p = 0 then
    if hi (div2 (hi (hi p))) = 0 then cp 1 (cp (lo (hi p)) (lo (div2 (hi (hi p)))))
    else cp 0 (cp (pred (lo (hi p))) (lo (div2 (hi (hi p)))))
  else p

theorem advanceD : Step (advance (M:=M)) := by
  intro Γ A i j a b
  have dv := Num.iter (s:=fun _ => toggle) (Num.const (cp 0 0)) b.hi.hi (by unfold toggle; fd)
  change Num A (fun t => div2 (hi (hi (j t)))) at dv
  unfold advance
  fd

def addr (n k : N M) := hi (iter (cp 0 (cp n k)) advance n)

theorem addrD {n k : Γ → N M} (a : Num A n) (b : Num A k) :
    Num A (fun t => addr (n t) (k t)) :=
  (Num.iter (s:=fun _ => advance) ((Num.const _).cp (a.cp b)) a
    (advanceD (Num.norm (V.last _)).up (Num.norm (V.last _)))).hi

theorem addr0 (k : N M) : addr 0 k = cp 0 k := by rw [addr,iter_zero _ advanceD,hi_cp]

theorem fire (p n : N M) : iter p advance (S n) = iter (advance 0 p) advance n := by
  apply D.ind (r:=fun i => iter p advance (S i) = iter (advance 0 p) advance i) _ _ _ n
  · have c (x : N M) {i : M.obj → N M} (v : Num (base M) i) :=
      Num.iter (s:=fun _ => advance) (Num.const x) v
        (advanceD (Num.norm (V.last _)).up (Num.norm (V.last _)))
    exact (c p (Num.norm (V.root M)).s).eq (c _ (Num.norm (V.root M)))
  · rw [iter_succ _ advanceD,iter_zero _ advanceD,iter_zero _ advanceD]
  intro i h; rw [iter_succ _ advanceD,h,iter_succ (advance 0 p) advanceD]; try rfl

theorem stay (p n : N M) : iter (cp 1 p) advance n = cp 1 p := by
  apply D.ind (r:=fun i => iter (cp 1 p) advance i = cp 1 p) _ (iter_zero _ advanceD) _ n
  · apply Num.eq _ (Num.const _)
    exact Num.iter (s:=fun _ => advance) (Num.const _) (Num.norm (V.root _))
      (advanceD (Num.norm (V.last _)).up (Num.norm (V.last _)))
  intro i h; rw [iter_succ _ advanceD,h]; simp only [advance,lo_cp,ite_eq_right nz]

theorem addrEven (n k : N M) : addr (S n) (ev k) = cp (S n) k := by
  rw [addr,fire]
  simp only [advance,lo_cp,hi_cp,div_even,ite_true,stay]

theorem addrOdd (n k : N M) : addr (S n) (S (ev k)) = addr n k := by
  rw [addr,fire]
  simp only [advance,lo_cp,hi_cp,div_odd,ite_true,ite_eq_right nz,pred_s,addr]

theorem addr_bound (n k : N M) : lo (addr n k) ≤ n := by
  apply D.ind (r:=fun i => ∀ j, lo (addr i j) ≤ i) _ _ _ n k
  · apply D.allN
    exact (addrD (Num.norm (V.root _)).up (Num.norm (V.last _))).lo.le (Num.norm (V.root _)).up
  · intro j; rw [addr0,lo_cp]; exact refl _
  intro i h j
  obtain ⟨u,rfl|rfl⟩ := parity j
  · rw [addrEven,lo_cp]; exact refl _
  rw [addrOdd]; exact ll (h _) (.inr (next i))

theorem addr_inj (e : addr n k = addr n l) : k = l := by
  apply D.ind (r:=fun i => ∀ a b, addr i a = addr i b → a = b) _ _ _ n k l e
  · repeat' first | with_reducible apply addrD | fo5
  · intro a b h; rw [addr0,addr0] at h; exact (cp_inj h).2
  intro i h a b v
  obtain ⟨s,rfl|rfl⟩ := parity a <;> obtain ⟨t,rfl|rfl⟩ := parity b <;>
    simp only [addrEven,addrOdd] at v
  · rw [(cp_inj v).2]
  · have c := addr_bound i t
    rw [← v,lo_cp] at c
    exact (ir _ (Sle.mp c)).elim
  · have c := addr_bound i s
    rw [v,lo_cp] at c
    exact (ir _ (Sle.mp c)).elim
  rw [h _ _ v]

end Joined224
