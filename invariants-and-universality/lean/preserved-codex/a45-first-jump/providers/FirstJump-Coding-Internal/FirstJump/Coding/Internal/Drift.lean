import FirstJump.Coding.Internal.Choice
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

theorem mean_rows (a : Majorant H) (z : SeqD Z) (n m : N M) :
    Later fun q => stretch (accum (rows H Z n q m) (pow q)) n ≤ times (mass q) m := by
  have u : GridDef H := a.internal
  apply D.ind (r:=fun m => Later fun q =>
    stretch (accum (rows H Z n q m) (pow q)) n ≤ times (mass q) m) _ _ _ m
  · apply laterD
    let k := (Num.norm (V.root M)).up
    let q := Num.norm (V.last (base M))
    let f := rowsD u z.fixed (Num.const n) q k
    exact (stretchD (sumD (powerD q) f) (Num.const n)).le (timesD (massD q) k)
  · apply Later.always
    intro q
    rw [rows_zero u z,sum_const,zero_stretch,zero_stretch,times_zero]
    exact refl _
  intro m ih
  apply (ih.both (a.mean n (Z m))).map
  intro q h
  rw [rows_s u z,sum_add (rows_in u z _ _ _) (u.row _ _ _),stretch_add,times_s]
  exact sum_mono h.1 h.2

theorem high_level (a : Majorant H) (z : SeqD Z) (y : Real M) (j : N M) (l : S k ≤ n) :
    Later fun q => stretch (normOne q (rows H Z n q (pow j))
      (rows H (fun _ => y) n q (pow j))) k ≤ stretch (mass q) j := by
  have u : GridDef H := a.internal
  apply ((mean_rows a z n (pow j)).both
    (mean_rows (Z:=fun _ => y) a (constSeq y) n (pow j))).map
  intro q hq
  rw [times_comm,times_pow] at hq
  have f := rows_in u z n q (pow j)
  have g := rows_in (Z:=fun _ => y) u (constSeq y) n q (pow j)
  have h := sum_le (n:=pow q) (dist_in f g) (add_in f g) (fun _ _ => abs_le _ _)
  rw [sum_add f g] at h
  exact ll (stretch_mono k h) (halves_budget (ll (scale_order _ l) hq.1)
    (ll (scale_order _ l) hq.2))

def variation (H : N M → Real M → N M → Fn M) (y : Real M) (d e n j l q : N M) :=
  normOne q (rows H (children y d e l) n q (pow j)) (rows H (fun _ => y) n q (pow j))

theorem variationD {E L Q : Γ → N M} (a : GridDef H) (y : RV A Y) (d : Num A I)
    (e : Num A E) (n : Num A J) (j : Num A K) (l : Num A L) (q : Num A Q) :
    Num A (fun z => variation H (Y z) (I z) (E z) (J z) (K z) (L z) (Q z)) :=
  normD q (rowsD a (kidsD y d e l) n q (powerD j)) (rowsD a (sameD y) n q (powerD j))

theorem state_drift (a : Majorant H) (d w n : N M) (h : i < pow (spanBits d w)) :
    Later fun q =>
      stretch (variation H (parentAt d w i) d (bitAt d w i) n (bits d w) (chosen H d w) q)
        (rate d w) ≤ stretch (mass q) (bits d w) := by
  rcases split_lt n (S (rate d w)) with l|l
  · apply Later.map ((chosen_spec a d w).2 i h n l)
    intro q hq
    exact power_l1 (rows_in a.internal (kids _ _ _ _) _ _ _)
      (rows_in (Z:=fun _ => parentAt d w i) a.internal (constSeq _) _ _ _) rfl hq
  exact high_level a (kids _ _ _ _) _ _ l

def stateCost (H : N M → Real M → N M → Fn M) (d w n q i : N M) :=
  variation H (parentAt d w i) d (bitAt d w i) n (bits d w) (chosen H d w) q

def drift (H : N M → Real M → N M → Fn M) (d n q : N M) :=
  accum (stateCost H d (pastRows H d) n q) (pow (spanBits d (pastRows H d)))

theorem costD {Q L : Γ → N M} (a : GridDef H) (d : Num A I) (w : Num A J) (n : Num A K)
    (q : Num A Q) (i : Num A L) : Num A (fun z => stateCost H (I z) (J z) (K z) (Q z) (L z)) :=
  variationD a (parentD d w i) d (bitAtD d w i) n (bitsD d w) (chosenD a d w) q

theorem cost_in (a : GridDef H) (d w n q : N M) : Inside (stateCost H d w n q) :=
  graph_exists (costD a (Num.const d) (Num.const w) (Num.const n) (Num.const q)
    (Num.norm (V.root M)))

theorem pastD (a : GridDef H) (d : Num A I) :
    Num A (fun z => pastRows H (I z)) := histD (clockStep (instructionD a)) d

theorem driftD (a : GridDef H) (d : Num A I) (n : Num A J) (q : Num A K) :
    Num A (fun z => drift H (I z) (J z) (K z)) :=
  let w := pastD a d
  sumD (F:=fun z => stateCost H (I z) (pastRows H (I z)) (J z) (K z))
    (powerD (spanD d w)) (costD a d.up w.up n.up q.up (Num.norm (V.last A)))

theorem drift_bound (a : Majorant H) (d n : N M) :
    Later fun q => stretch (drift H d n q) d ≤ stretch (mass q) (width (plan H) d) := by
  let w := pastRows H d
  have h : Later (fun q => ∀ i, i < pow (spanBits d w) →
      stretch (stateCost H d w n q i) (rate d w) ≤ stretch (mass q) (bits d w)) := by
    apply finite_later (P:=fun i q => stretch (stateCost H d w n q i) (rate d w)
      ≤ stretch (mass q) (bits d w))
    · exact fun i q => (stretchD (costD a.internal (Num.const _) (Num.const _)
        (Num.const _) q i) (Num.const _)).le (stretchD (massD q) (Num.const _))
    exact fun _ hi => state_drift a _ _ _ hi
  apply h.map
  intro q hq
  have g := sum_box (scale_in (cost_in a.internal d w n q) (rate d w)) hq
  rw [sum_scale (cost_in a.internal _ _ _ _),rate,stretch_assoc] at g
  rw [width_plan]
  exact cancel_stretch g

end FirstJump.Coding.Internal
