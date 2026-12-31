import MartinLR.Passage.Limit
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

/-- n, cutoff exponent i, word w, information depth l, outer tape. The
mark and other fixed parameters may enter every table. -/
abbrev Reports (M : Model.{u}) := N M → N M → N M → N M → Real M → Prop
structure Tables (H : Reports M) : Prop where
  internal : ∀ {Γ : Type u} {A : Ctx M Γ} {I J K L : Γ → N M} {R : Γ → Real M},
    Num A I → Num A J → Num A K → Num A L → RV A R →
      D A (fun z => H (I z) (J z) (K z) (L z) (R z))
  known : ∀ n i w l, Local l (H n i w l)
  validWord : ∀ n i w l r, H n i w l r → Level n w
  full : ∀ n l r w, Level n w → H n n w l r

variable {H : Reports M}
def occurs (H : Reports M) (t n i : N M) (r : Real M) (w : N M) :=
  ∃ l, n ≤ l ∧ l ≤ t ∧ H n i w l r
def inUnion (H : Reports M) (n i : N M) (r : Real M) (w : N M) :=
  ∃ l, n ≤ l ∧ H n i w l r
def seenWidth (H : Reports M) (t n i : N M) (r : Real M) :=
  tally (occurs H t n i r) (alphabet n)
def unionCount (H : Reports M) (n i : N M) (r : Real M) :=
  tally (inUnion H n i r) (alphabet n)
def earlyQ (H : Reports M) (t n : N M) :=
  widthCost (seenWidth H t n) n
def finalQ (H : Reports M) (n : N M) :=
  widthCost (unionCount H n) n

variable {T I W : Γ → N M} {R : Γ → Real M}
theorem Tables.occursD (a : Tables H) (t : Num A T) (n : Num A i) (b : Num A I)
    (r : RV A R) (w : Num A W) :
    D A (fun z => occurs H (T z) (i z) (I z) (R z) (W z)) := by
  let l := Num.norm (V.last A)
  exact D.exN ((n.up.le l).and ((l.le t.up).and (a.internal n.up b.up w.up l r.up)))

theorem Tables.unionD (a : Tables H) (n : Num A i) (b : Num A I)
    (r : RV A R) (w : Num A W) :
    D A (fun z => inUnion H (i z) (I z) (R z) (W z)) := by
  let l := Num.norm (V.last A)
  exact D.exN ((n.up.le l).and (a.internal n.up b.up w.up l r.up))

theorem Tables.seenD (a : Tables H) (t : Num A T) (n : Num A i) (b : Num A I) (r : RV A R) :
    Num A (fun z => seenWidth H (T z) (i z) (I z) (R z)) :=
  tallyD (P:=fun z => occurs H (T z) (i z) (I z) (R z))
    (a.occursD t.up n.up b.up r.up (Num.norm (V.last _))) (lastD n).s

theorem Tables.countD (a : Tables H) (n : Num A i) (b : Num A I) (r : RV A R) :
    Num A (fun z => unionCount H (i z) (I z) (R z)) :=
  tallyD (P:=fun z => inUnion H (i z) (I z) (R z))
    (a.unionD n.up b.up r.up (Num.norm (V.last _))) (lastD n).s

theorem Tables.widthRow (a : Tables H) (n : N M) : Scalar (unionCount H n) :=
  fun i r => a.countD (Num.const _) i r
theorem Tables.stageRow (a : Tables H) (t n : N M) : Scalar (seenWidth H t n) :=
  fun i r => a.seenD (Num.const _) (Num.const _) i r

theorem Tables.earlyD (a : Tables H) : rowCodes (earlyQ H) := by
  intro Γ A T I X t i x
  let b := Num.norm (V.last A)
  let z := i.up.cut b
  exact sigmaD (F:=fun y j => dyadicTerm (seenWidth H (T y) (I y)) (I y) j (X y)) i.s
    (timesD (powD (z.add z)) (a.seenD t.up i.up b x.up))

theorem Tables.finalD (a : Tables H) : Scalar (finalQ H) := by
  intro Γ A I X i x
  let b := Num.norm (V.last A)
  let z := i.up.cut b
  exact sigmaD (F:=fun y j => dyadicTerm (unionCount H (I y)) (I y) j (X y)) i.s
    (timesD (powD (z.add z)) (a.countD i.up b x.up))

theorem Tables.unionCard (a : Tables H) (n i : N M) (r : Real M) :
    Card (inUnion H n i r) (unionCount H n i r) := by
  have b : LocalPred M (inUnion H n i r) := fun w =>
    a.unionD (Num.const n) (Num.const i) (RV.const r) w
  have h (w) (v : inUnion H n i r w) : w < alphabet n := by
    obtain ⟨l,_,z⟩ := v
    exact ltS.mpr (level_le _ _ (a.validWord _ _ _ l _ z))
  have z := tally_card b (alphabet n)
  rw [show (fun w => inUnion H n i r w ∧ w < alphabet n) = inUnion H n i r from
    funext fun w => propext ⟨And.left,fun e => ⟨e,h w e⟩⟩] at z
  exact z

theorem Tables.union_bound (a : Tables H) (r : Real M) (u : s ≤ n) :
    stretch (unionCount H n s r) (ev (IU823FO.cut n s)) ≤ finalQ H n r :=
  width_term (a.widthRow n) r u

theorem occurs_mono (H : Reports M) (n i : N M) (r : Real M) (a : s ≤ t)
    (x : occurs H s n i r w) : occurs H t n i r w := by
  obtain ⟨l,h,b,g⟩ := x
  exact ⟨l,h,ll b a,g⟩

theorem Tables.seen_mono (a : Tables H) (u : s ≤ t) (n i : N M) (r : Real M) :
    seenWidth H s n i r ≤ seenWidth H t n i r :=
  tally_mono (fun w => a.occursD (Num.const s) (Num.const n) (Num.const i) (RV.const r) w)
    (fun w => a.occursD (Num.const t) (Num.const n) (Num.const i) (RV.const r) w)
    (fun _ _ h => occurs_mono _ _ _ _ u h)

theorem width_mono {U V₀ : Process M} (u : Scalar U) (v : Scalar V₀) (n : N M) (x : Real M)
    (h : ∀ i, i ≤ n → U i x ≤ V₀ i x) :
    widthCost U n x ≤ widthCost V₀ n x :=
  sigma_mono (tapeIn (dyadicD u n) x) (tapeIn (dyadicD v n) x)
    (fun i b => left_mono _ (h i (ltS.mp b)))

theorem Tables.early_mono (a : Tables H) (s t : N M) (u : s ≤ t) (n : N M) (x : Real M) :
    earlyQ H s n x ≤ earlyQ H t n x :=
  width_mono (a.stageRow s n) (a.stageRow t n) _ _ (fun i _ => a.seen_mono u n i x)

theorem Tables.localWidth (a : Tables H) (t n i : N M) : Window t (seenWidth H t n i) := by
  intro x y h
  have q (x y : Real M) (g : Agree x y t) (w) : occurs H t n i x w → occurs H t n i y w := by
    rintro ⟨l,u,v,d⟩
    exact ⟨l,u,v,a.known _ _ _ _ x y (g.mono v) d⟩
  exact congrArg (fun p => tally p (alphabet n))
    (funext fun w => propext ⟨q _ _ h w,q _ _ (fun j k => (h j k).symm) w⟩)

theorem Tables.localCost (a : Tables H) (t n : N M) : Window t (earlyQ H t n) := by
  intro x y h
  apply sigma_eq (tapeIn (dyadicD (a.stageRow t n) n) x) (tapeIn (dyadicD (a.stageRow t n) n) y)
  intro i _
  change times _ (seenWidth H t n i x) = times _ (seenWidth H t n i y)
  rw [a.localWidth t n i x y h]

theorem Tables.catches (a : Tables H) (n i : N M) (r : Real M) :
    ∃ t, unionCount H n i r ≤ seenWidth H t n i r := by
  let P := fun w t => inUnion H n i r w → occurs H t n i r w
  have z : SeqDef M P := fun w t =>
    (a.unionD (Num.const n) (Num.const i) (RV.const r) w).imp
      (a.occursD t (Num.const n) (Num.const i) (RV.const r) w)
  have d (w : N M) : ∃ t, P w t := by
    by_cases h : inUnion H n i r w
    · obtain ⟨l,v,b⟩ := h
      exact ⟨l,fun _ => ⟨l,v,refl _,b⟩⟩
    exact ⟨0,fun y => (h y).elim⟩
  obtain ⟨t,u⟩ := simultaneous z (alphabet n) (fun w _ => d w)
    (fun _ _ _ l q v => occurs_mono _ _ _ _ l (q v))
  exact ⟨t,tally_mono
    (fun w => a.unionD (Num.const n) (Num.const i) (RV.const r) w)
    (fun w => a.occursD (Num.const t) (Num.const n) (Num.const i) (RV.const r) w) u⟩

theorem Tables.reaches (a : Tables H) (n : N M) (x : Real M) :
    ∃ t, finalQ H n x ≤ earlyQ H t n x := by
  let P := fun i t => unionCount H n i x ≤ seenWidth H t n i x
  have d : SeqDef M P := fun i t => (a.countD (Num.const n) i (RV.const x)).le
    (a.seenD t (Num.const n) i (RV.const x))
  obtain ⟨t,h⟩ := simultaneous d (S n) (fun i _ => a.catches _ _ x)
    (fun _ _ _ l q => ll q (a.seen_mono l _ _ _))
  exact ⟨t,width_mono (a.widthRow _) (a.stageRow _ _) _ _ (fun i l => h i (ltS.mpr l))⟩

end MartinLR.Weighted
