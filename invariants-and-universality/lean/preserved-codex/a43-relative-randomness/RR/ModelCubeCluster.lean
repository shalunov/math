import RR.ModelCubeBrouwer
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Lottery
variable {Y : N M → Real M}

def Recurs (Y : N M → Real M) (i w : N M) :=
  ∀ n, ∃ k, n ≤ k ∧ Cyl (Y k) i = w

theorem recursD (v : RowsD Y) : SeqDef M (Recurs Y) := by
  intro Γ A i j a b
  apply D.allN
  apply D.exN
  have t := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le t).and ((cylD (v t) a.up.up).eq b.up.up)

def decideBit (Y : N M → Real M) (i w : N M) :=
  if Recurs Y (S i) (extend w 0) then 0 else (1 : N M)

def advanceBit (Y : N M → Real M) (i w : N M) := extend w (decideBit Y i w)

theorem decideD (v : RowsD Y) (a : Num A i) (b : Num A j) :
    Num A (fun z => decideBit Y (i z) (j z)) :=
  Num.cond (recursD v a.s (b.lo.s.cp ((Num.const 0).cp b.hi))) (Num.const _) (Num.const _)

theorem advance_step (v : RowsD Y) : Step (advanceBit Y) :=
  fun a b => b.lo.s.cp ((decideD v a b).cp b.hi)

theorem recurs_next (u : Recurs Y n w) : Recurs Y (S n) (advanceBit Y n w) := by
  unfold advanceBit decideBit
  split
  · assumption
  rename_i e
  obtain ⟨m,r⟩ := Classical.not_forall.mp e
  intro d
  obtain ⟨k,h,c⟩ := u (plus m d)
  have b : bit (Y k) n = 0 ∨ bit (Y k) n = 1 := by unfold bit; split <;> simp
  rcases b with b|b
  · exact (r ⟨k,ll (leP _ _) h,by rw [cyl_extend,c,b]⟩).elim
  exact ⟨k,ll (leQ _ _) h,by rw [cyl_extend,c,b]⟩

theorem cluster (v : RowsD Y) :
    ∃ r : Real M, ∀ i n, ∃ k, n ≤ k ∧ Agree r (Y k) i := by
  let w := iter (cp 0 0) (advanceBit Y)
  have d : Inside w := graph_exists (Num.iter (s:=fun _ => advanceBit Y) (Num.const _)
    (Num.norm (V.root M)) (advance_step v (Num.norm (V.last (base M))).up (Num.norm (V.last _))))
  have g (i : N M) : Recurs Y i (w i) := by
    apply D.ind (r:=fun j => Recurs Y j (w j)) _ _ _ i
    · let l := Num.norm (V.root M)
      exact recursD v l ((FnV.fixed d).call l)
    · intro n
      exact ⟨n,refl _,((level_zero _).mp ⟨Y n,rfl⟩).trans (iter_zero _ (advance_step v)).symm⟩
    intro j h
    rw [show w (S j) = advanceBit Y j (w j) from iter_succ _ (advance_step v) _]
    exact recurs_next h
  let t := fun i => decideBit Y i (w i)
  have ht : Inside t := graph_exists (decideD v (Num.norm (V.root M))
    ((FnV.fixed d).call (Num.norm (V.root M))))
  let r := tape t
  have eq (i : N M) : Cyl r i = w i := by
    apply D.ind (r:=fun j => Cyl r j = w j) _ _ _ i
    · let l := Num.norm (V.root M)
      exact (cylD (RV.const r) l).eq ((FnV.fixed d).call l)
    · exact ((level_zero _).mp ⟨r,rfl⟩).trans (iter_zero _ (advance_step v)).symm
    intro j q
    change Cyl (tape t) (S j) = _
    rw [cyl_extend,ht.bit_tape,show w (S j) = advanceBit Y j (w j) from
      iter_succ _ (advance_step v) _]
    change extend (Cyl r j) (bool (t j)) = extend (w j) (t j)
    rw [q]
    unfold t decideBit;split <;> simp
  refine ⟨r,fun i n => ?_⟩
  obtain ⟨k,u,a⟩ := g i n
  exact ⟨k,u,agreeCyl (by rw [eq,← a];exact own _ _)⟩

end RR.Internal.Cubical
