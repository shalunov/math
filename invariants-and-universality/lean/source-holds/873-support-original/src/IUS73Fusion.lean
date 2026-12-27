import IUS73Escape
/-! Definable recursion through all internal programs. A successor
commits a long enough prefix of a mask replacing the high rows. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

variable {Q R : M.obj}

theorem shrink (ad : AD M) (h : Full I a H Q) (s : M.sub R Q) : Full I a H R := by
  have v := freeze ad h
  apply fair_mono (fair_both (((evenSlots M).fair_equiv _).mpr v) (mix_fair R v))
  rintro t ⟨x,y⟩
  obtain ⟨z,b,c⟩ := fair_nonempty (fair_both x y)
  have e : mix Q (arrayTape t) z = mix Q (pairMix R t) z := by
    apply Real.by_bit; intro j
    rw [mix_bit,mix_bit,pairMix,mix_bit]
    split
    · rfl
    next l => rw [ite_eq_right (fun r => l (s _ r))]
  unfold EqualOn
  change output I a H (arrayTape t) = output I a H (mix Q (arrayTape t) z) at b
  rw [b,e,c]

def high (n : N M) := IU881.cut M M.omega (fun x => n ≤ lo (asN M x))
theorem high_mem (n j : N M) : M.mem j.v (high n) ↔ n ≤ lo j := by
  rw [high,mem_cut _ ((Num.const n).le (Num.norm (V.root M)).lo),asN_v,and_iff_right j.ok]

def proposal (w : N M) := tape (fun i =>
  if i < lo w then bit (unword w) i else if lo w ≤ lo i then 1 else 0)

theorem propD (t : Num A i) : RV A fun a => proposal (i a) := by
  let j := Num.norm (V.last A)
  exact FnV.tape (t:=fun a n => if n < lo (i a) then bit (unword (i a)) n else
    if lo (i a) ≤ lo n then 1 else 0) (Num.cond (j.lt t.up.lo)
    (bitD (unwordD t.up) j) (Num.cond (t.up.lo.le j.lo) (Num.const 1) (Num.const 0)))

theorem proposal_bit (w i : N M) :
    bit (proposal w) i =
    if i < lo w then bit (unword w) i else if lo w ≤ lo i then 1 else 0 := by
  let j := Num.norm (V.root M)
  have h : Inside (fun i => if i < lo w then bit (unword w) i else
      if lo w ≤ lo i then 1 else 0) :=
    graph_exists (Num.cond (j.lt (Num.const _)) (bitD (RV.const _) j)
      (Num.cond ((Num.const _).le j.lo) (Num.const 1) (Num.const 0)))
  rw [proposal,h.bit_tape]
  split
  · exact bit_bool _ _
  split <;> simp

theorem contains_high (w : N M) : M.sub (high (lo w)) (proposal w).v := by
  intro x r
  let i : N M := ⟨x,((mem_cut _ ((Num.const (lo w)).le
    (Num.norm (V.root M)).lo) _).mp r).1⟩
  have l := (high_mem (lo w) i).mp r
  apply (bit_one (i:=i)).mp
  rw [proposal_bit,ite_eq_right (nlt (ll l (IU873.Machine.lo_le i))),ite_eq_left l]

variable (W C : Real M) (k₀ : N M)
def spanN (p w : N M) :=
  minim (budget W C p (plus k₀ (S p)) (proposal w).v)
def advance (p w : N M) :=
  Cyl (proposal w) (plus (S (lo w)) (spanN W C k₀ p w))

theorem advanceD : Step (advance W C k₀) := by
  intro Γ A i j u v
  apply cylD (propD v)
  apply Num.add v.lo.s
  apply minD (P:=fun a => budget W C (i a) (plus k₀ (S (i a))) (proposal (j a)).v)
  exact budgetD _ _ u.up ((Num.const _).add u.up.s) (propD v.up).v (Num.norm (V.last A))

variable (w₀ : N M)
def chain (p : N M) := iter w₀ (advance W C k₀) p

theorem chainD (v : Num A i) : Num A fun t => chain W C k₀ w₀ (i t) :=
  Num.iter (s:=fun _ => advance W C k₀) (Num.const _) v
    (advanceD W C k₀ (Num.norm (V.last _)).up (Num.norm (V.last _)))

local notation "w" => chain W C k₀ w₀

theorem chain_zero : w 0 = w₀ := iter_zero _ (advanceD _ _ _)
theorem chain_up (p : N M) : w (S p) = advance W C k₀ p (w p) :=
  iter_succ _ (advanceD _ _ _) _

theorem grow_length (p : N M) :
    lo (w (S p)) = plus (S (lo (w p))) (spanN W C k₀ p (w p)) := by
  rw [chain_up,advance,Cyl,lo_tab]

theorem chain_length (p : N M) : p ≤ lo (w p) := by
  apply D.ind (r:=fun i => i ≤ lo (w i)) _ (zle _) _ p
  · let n := Num.norm (V.root M)
    exact n.le (chainD W C k₀ w₀ n).lo
  intro i h
  rw [grow_length]
  exact ll (monoS h) (leP _ _)

theorem chain_next (p i : N M) (l : i < lo (w (S p))) :
    bit (unword (w (S p))) i = bit (proposal (w p)) i := by
  rw [chain_up,advance]
  rw [grow_length] at l
  exact (unword_agree _ _ i l).symm

theorem chain_after (p q i : N M) (h : i < lo (w p)) (l : p ≤ q) :
    i < lo (w q) ∧ bit (unword (w q)) i = bit (unword (w p)) i := by
  revert l
  apply D.ind (r:=fun j => p ≤ j → i < lo (w j) ∧
    bit (unword (w j)) i = bit (unword (w p)) i) _ _ _ q
  · let j := Num.norm (V.root M)
    let v := chainD W C k₀ w₀ j
    exact ((Num.const _).le j).imp (((Num.const _).lt v.lo).and
      ((bitD (unwordD v) (Num.const i)).eq (Num.const _)))
  · rintro (e|e)
    · rw [← e];exact ⟨h,rfl⟩
    exact (lt0 _ e).elim
  intro j ih t
  rcases t with e|e
  · rw [← e];exact ⟨h,rfl⟩
  obtain ⟨v,u⟩ := ih (ltS.mp e)
  have r : i < lo (w (S j)) := by rw [grow_length];exact tll (trans v (next _)) (leP _ _)
  exact ⟨r,by rw [chain_next _ _ _ _ _ _ r,proposal_bit,ite_eq_left v,u]⟩
end IU873Support
