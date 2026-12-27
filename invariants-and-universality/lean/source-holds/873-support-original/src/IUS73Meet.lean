import IUS73Capture
/-! The meet operation for a candidate support and a co-singleton. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

def turn (Q : M.obj) (j : N M) :=
  let i := lo (div2 j)
  if M.mem i.v Q then
    if hi (div2 j) = 0 then S (ev i) else ev i
  else j

theorem turn_in (Q : M.obj) : Inside (turn Q) := by
  let j := Num.norm (V.root M)
  let d := (FnV.fixed (compDiv (M:=M) (fun _ => 0)).1).call j
  let i := d.lo
  exact graph_exists (Num.cond (i.v.mem (V.const Q))
    (Num.cond (d.hi.eq (Num.const 0)) (i.add i).s (i.add i)) j)

def swapSlots (M : Model.{u}) (Q : M.obj) : Slots M where
  f := turn Q
  g := turn Q
  hf := turn_in _
  hg := turn_in _
  back j := by
    rcases parity j with ⟨i,rfl|rfl⟩ <;> by_cases h : M.mem i.v Q <;>
      simp [turn,div_even,div_odd,h,nz]

theorem swap_left (Q : M.obj) (t : Real M) :
    arrayTape ((swapSlots M Q).sample t) = pairMix Q t := by
  apply Real.by_bit;intro i
  rw [arrayTape,Slots.sample_bit,Slots.sample_bit,pairMix,mix_bit,
    arrayTape,freshTape,Slots.sample_bit,Slots.sample_bit]
  change bit t (turn Q (ev i)) = if M.mem i.v Q then bit t (S (ev i)) else bit t (ev i)
  by_cases h : M.mem i.v Q <;> simp [turn,div_even,h]

theorem swap_right (Q : M.obj) (t : Real M) :
    freshTape ((swapSlots M Q).sample t) = mix Q (freshTape t) (arrayTape t) := by
  apply Real.by_bit;intro i
  rw [freshTape,Slots.sample_bit,Slots.sample_bit,mix_bit,
    arrayTape,freshTape,Slots.sample_bit,Slots.sample_bit]
  change bit t (turn Q (S (ev i))) = if M.mem i.v Q then bit t (ev i) else bit t (S (ev i))
  by_cases h : M.mem i.v Q <;> simp [turn,div_odd,h,nz]

def mask (T : M.obj) := IU881.cut M M.omega fun j => M.mem (lo (asN M j)).v T
theorem maskV {q : Γ → M.obj} (d : V A q) : V A fun a => mask (q a) :=
  vcut (V.const _) ((Num.norm (V.last A)).lo.v.mem d.up)

theorem mask_mem (T : M.obj) (i j : N M) :
    M.mem (cp i j).v (mask T) ↔ M.mem i.v T := by
  rw [mask,mem_cut _ ((Num.norm (V.root M)).lo.v.mem (V.const T)),asN_v,lo_cp,
    and_iff_right (cp i j).ok]

theorem row_mix (T : M.obj) (x y : Real M) (i : N M) :
    IU881.row M (mix (mask T) x y) i =
      if M.mem i.v T then IU881.row M y i else IU881.row M x i := by
  apply Real.by_bit; intro j
  rw [row_sample,Slots.sample_bit,mix_bit]
  change (if M.mem (cp i j).v (mask T) then bit y (cp i j) else bit x (cp i j)) = _
  rw [mask_mem]
  split <;> rw [row_sample,Slots.sample_bit] <;> rfl

theorem same_rows (I a H : M.obj) {x y : Real M}
    (d : ∀ j, IU881.row M x j = IU881.row M y j) : output I a H x = output I a H y := by
  unfold output
  apply congrArg (read M H)
  apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
  intro i h
  rw [vector_get _ _ h,vector_get _ _ h,d]

theorem singleton_full (ad : AD M) {i : N M} {T : M.obj}
    (u : ∀ j : N M, M.mem j.v T ↔ i = j) (v : Fair M (Unchanged I a H i)) :
    Full I a H (mask T) := by
  apply byContradiction
  intro h
  have g := sections ad (P:=Unchanged I a H i)
    (fun t => unchangedD I a H (Num.const i) t) v
  have f := sections ad (P:=fun t => ¬EqualOn I a H (mask T) t)
    (fun t => (equalD _ _ _ (V.const _) t).neg) (disjoint_of_not_full ad h)
  obtain ⟨x,q,r⟩ := fair_nonempty (fair_both g f)
  obtain ⟨y,e,p⟩ := fair_nonempty (fair_both (((rowSlots i).fair_equiv _).mpr q) r)
  simp only [Unchanged,EqualOn,pair_join,(split_join _ _).1,(split_join _ _).2] at e p
  apply p
  apply e.trans
  apply same_rows
  intro j
  rw [row_mix,u]
  split
  next l => rw [← l,resample_same,row_sample]
  next l => rw [resample_other l]

theorem meet {T U V₀ : M.obj} (h : Full I a H (mask T)) (v : Full I a H (mask U))
    (s : ∀ j : N M, M.mem j.v V₀ ↔ M.mem j.v T ∨ M.mem j.v U)
    (d : ∀ j : N M, M.mem j.v T → ¬ M.mem j.v U) : Full I a H (mask V₀) := by
  apply fair_mono (fair_both h (((swapSlots M (mask T)).fair_equiv _).mpr v))
  rintro t ⟨e,g⟩
  unfold EqualOn pairMix at g
  rw [swap_left,swap_right] at g
  apply e.trans
  apply g.trans
  apply same_rows
  intro j
  unfold pairMix
  rw [row_mix,row_mix,row_mix,row_mix,s]
  by_cases l : M.mem j.v T
  · simp [l,d j l]
  simp [l]
end IU873Support
