import FirstJump.Internal.Estimates.Restrict
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal RR.Internal.Listing RR.Internal.Reading
variable {f : Fn M} {P : N M → Prop} {U : Real M → Prop}
  {i j k l b n : N M} {I J : Γ → N M}


def used (i : N M) :=
  i = cp (lo i) (hi i) ∧ (lo i = 0 ∨ lo i = 1 ∨ lo i = S 1 ∨ lo i = S (S 1))

theorem usedD : LocalPred M (used (M:=M)) := fun i =>
  (i.eq (i.lo.cp i.hi)).and ((i.lo.eq (Num.const _)).or ((i.lo.eq (Num.const _)).or
    ((i.lo.eq (Num.const _)).or (i.lo.eq (Num.const _)))))

def scatter (l i : N M) :=
  if lo i = 0 then ev (ev (ev (hi i)))
  else if lo i = 1 then S (ev (hi i))
  else if lo i = S 1 then ev (ev (S (ev (hi i))))
  else ev (S (ev (plus l (hi i))))

theorem scatter_in (l : N M) : Inside (scatter l) := by
  let i := Num.norm (V.root M)
  let j := i.hi.add i.hi
  let k := j.add j
  let a := (Num.const l).add i.hi
  let t := (a.add a).s
  let o := j.s.add j.s
  exact graph_exists (Num.cond (i.lo.eq (Num.const _)) (k.add k)
    (Num.cond (i.lo.eq (Num.const _)) j.s
      (Num.cond (i.lo.eq (Num.const _)) (o.add o) (t.add t))))

def undo (l i : N M) :=
  let a := lo (div2 i)
  let b := lo (div2 a)
  let c := lo (div2 b)
  if hi (div2 i) = 0 then
    if hi (div2 a) = 0 then
      if hi (div2 b) = 0 then cp 0 c else cp (S 1) c
    else cp (S (S 1)) (pick 0 (fun j => plus l j = b))
  else cp 1 a

theorem ne₁ (M : Model.{u}) : (1:N M) ≠ 0 := sn _
theorem ne₂ (M : Model.{u}) : S (1:N M) ≠ 1 :=
  fun e => ne₁ M (by simpa only [pred_s,show pred (1:N M) = 0 from pred_s 0] using congrArg pred e)
theorem ne₃ (M : Model.{u}) : S (S (1:N M)) ≠ 1 :=
  fun e => sn 1 (by simpa only [pred_s,show pred (1:N M) = 0 from pred_s 0] using congrArg pred e)
theorem ne₄ (M : Model.{u}) : S (S (1:N M)) ≠ S 1 :=
  fun e => ne₂ M (by simpa only [pred_s,show pred (1:N M) = 0 from pred_s 0] using congrArg pred e)

theorem scatter_left (l : N M) (v : used i) : undo l (scatter l i) = i := by
  have h (b : N M) : pick 0 (fun j => plus l j = plus l b) = b :=
    pick_spec rfl (fun _ e => cancel e)
  obtain ⟨e,v⟩ := v
  conv => rhs;rw [e]
  rcases v with g|g|g|g <;>
    simp only [undo,scatter,g,ne₁,ne₂,ne₃,ne₄,sn,ite_true,ite_false,
      div_even,div_odd,hi_cp,lo_cp,h]

theorem scatter_injective (l : N M) : ∀ i j, used i → used j → scatter l i = scatter l j →
    i = j := by
  intro i j h v e
  exact (scatter_left l h).symm.trans ((congrArg (undo l) e).trans (scatter_left l v))

end FirstJump.Internal.Estimates
