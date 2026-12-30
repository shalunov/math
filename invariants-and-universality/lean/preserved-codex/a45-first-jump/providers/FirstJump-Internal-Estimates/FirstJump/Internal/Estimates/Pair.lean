import FirstJump.Internal.Estimates.Sample
import FirstJump.Internal.Estimates.Fatou

/-! The product source is one model real with independent RR lanes zero and
one. ModelGrid counts all seeds at once, even for nonstandard widths. -/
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
open RR.Internal RR.Internal.Listing
variable {R U B b : N M} {cr : Coins R} {cu : Coins U}
    {P : N M → N M → Prop} {E : Real M → Prop}

theorem widthCoins (n : N M) : ∃ c : Coins (pow n), c.width = n := by
  obtain ⟨u,r⟩ := level_count n
  let a := tab (pow n) (val M u)
  have e (i) (c : i < pow n) : look a i = val M u i := look_tab (fnVal M u) c
  refine ⟨⟨n,a,fun i j s t h => r.1 i j s t ((e i s).symm.trans (h.trans (e j t))),?_⟩,rfl⟩
  intro w
  rw [r.2]
  exact ⟨fun ⟨i,y,v⟩ => ⟨i,y,(e i y).trans v⟩,fun ⟨i,y,v⟩ => ⟨i,y,(e i y).symm.trans v⟩⟩

theorem coins_eq (c : Coins R) : R = pow c.width :=
  (c.full.card (look_in _)).eq (level_count _)

theorem oneVolume (U : N M) : volume U 1 = U := by
  change iter 1 _ (S 0) = _
  rw [iter_succ _ (vol_step U),iter_zero _ (vol_step U),times_one]

theorem mul_pow (a n : N M) : times (pow n) a = stretch a n := by
  rw [pow,times_shift,times_comm,times_one]

theorem product_pow (cr : Coins R) (cu : Coins U) :
    times (volume U 1) R = pow (plus cr.width cu.width) := by
  rw [oneVolume]
  calc
    times U R = times (pow cu.width) (pow cr.width) := (congrArg (fun j => times j R) (coins_eq cu)).trans (congrArg (times _) (coins_eq cr))
    _ = _ := by rw [mul_pow,pow,pow,stretch_assoc]

def readings (cr : Coins R) (cu : Coins U) (g : Lottery.Grid 1 U)
    (P : N M → N M → Prop) (E : Real M → Prop) :=
  ∀ s j y, s < volume U 1 → j < R → g.readsSeeds cr cu s j y → (E y ↔ P s j)

def bits (P : N M → N M → Prop) (i j : N M) : N M :=
  if P j i then 1 else 0

theorem area_eq (P : N M → N M → Prop) (u r : N M) :
    area u r P = norm₁ r u (bits P) :=
  congrArg (sigma u) (funext (fun i => (tally_eq (P i) r).symm))

variable {g : Lottery.Grid 1 U}

theorem readings.localE (h : readings cr cu g P E) :
    Local (Grid.blockDepth cr cu 1) E := by
  intro x y e p
  obtain ⟨s,j,u,w,z⟩ := g.read_exists cr cu x
  exact (h s j y u w (g.read_local cr cu u w (refl _) x y e z)).mpr
    ((h s j x u w z).mp p)

theorem readings.mass (h : readings cr cu g P E) (d : SeqDef M P) :
    (vol E (Grid.blockDepth cr cu 1)).At (plus cr.width cu.width)
      (norm₁ R (volume U 1) (bits P)) := by
  have e : E = g.cylinders cr cu P := by
    funext y
    apply propext
    constructor
    · intro p
      obtain ⟨s,j,u,w,z⟩ := g.read_exists cr cu y
      exact ⟨s,j,u,w,(h s j y u w z).mp p,z⟩
    rintro ⟨s,j,u,w,p,z⟩
    exact (h s j y u w z).mpr p
  let l := Grid.blockDepth cr cu 1
  change stretch (size E l) _ = stretch _ l
  rw [e,g.cylinder_size cr cu (refl _) (area_card d _ _),area_eq]
  have p := Grid.cylinder_total cr cu (refl l)
  rw [product_pow cr cu,mul_pow] at p
  rw [times_comm,←times_shift,←p,mul_pow]

theorem readings.charge (h : readings cr cu g P E) (d : SeqDef M P)
    (r : Region M E) :
    Thin E b ↔ stretch (norm₁ R (volume U 1) (bits P)) b ≤ pow (plus cr.width cu.width) := by
  have a := h.mass d
  let y := Dyad.unit (M:=M) b
  have v : y.At (plus (plus cr.width cu.width) b) (pow (plus cr.width cu.width)) :=
    (Dyad.own y).up' _
  have z := (a.up b).le v
  exact ⟨fun t => z.mp (clopen_price r h.localE t),
    fun t => Reading.clopen_thin r h.localE (z.mpr t)⟩

end FirstJump.Internal.Estimates
