import MartinLR.Grid.Packing
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
variable {U X Y : Real M}

def Printed (f : Fn M) (k b : N M) (Y : Real M) :=
  ∃ i, i < b ∧ ∃ w, f (cp k i) = cp 1 w ∧ InCyl Y w

theorem finite_print (a : Inside f) (h : Enumerates f U) (k n : N M) :
    ∃ b, ∀ Y, stage U k n Y → Printed f k b Y := by
  let G := fun i v => ∃ w, lo w ≤ n ∧ f (cp k i) = cp 1 w ∧ InCyl (sample v) w
  have u : SeqDef M G := by
    intro Γ A I J i j
    let w := Num.norm (V.last A)
    exact D.exN ((w.lo.le (Num.const _)).and
      ((((FnV.fixed a).call ((Num.const _).cp i.up)).eq ((Num.const _).cp w)).and
        (inCylD (sampleD j.up) w)))
  have e (v) (p : Hit U k n v) : ∃ i, G i v := by
    obtain ⟨y,rfl,w,l,m,r⟩ := p
    obtain ⟨i,t⟩ := (h _ _).mp m
    exact ⟨i,w,l,t,r.transfer ((agreeCyl (sample_mem _)).mono l)⟩
  obtain ⟨b,r⟩ := cover_bound (hit_pred U k n) (hit_count U k n).bounded u e
  refine ⟨b,fun y s => ?_⟩
  obtain ⟨i,hi,w,l,t,z⟩ := r (Cyl y n) ⟨y,rfl,s⟩
  exact ⟨i,hi,w,t,z.transfer (fun j hj => (agreeCyl (sample_mem (Cyl y n)) j (tll hj l)).symm)⟩

/-- Finite sets of emissions are described at any finer common depth.
    P are the distinct possible roots and J are the printed timely
    subintervals in their actual chronological order, with empty padding.
    The small-leaf and pre-inclusion estimates are local to one root. -/
structure Batch (M : Model.{u}) where
  roots : N M
  width : N M
  P : N M → Real M → Prop
  J : N M → N M → Real M → Prop
  rp : ChoiceDef M P
  leaf : ∀ i, i < roots → ChoiceDef M (J i)
  family : ChoiceDef M (fun i => initial (J i) width)

namespace Batch
variable (B : Batch M)
def Valid (t d : N M) :=
  (∀ i, i < B.roots → Local d (B.P i)) ∧
  (∀ i j, i < j → j < B.roots → ∀ x, B.P i x → B.P j x → False) ∧
  (∀ i, i < B.roots → ∀ j, j < B.width → t*size (B.J i j) d ≤ size (B.P i) d) ∧
  (∀ i, i < B.roots → ∀ j, j < B.width → (∃ x, B.J i j x) →
    t*sigma j (fun y => size (B.J i y) d) < 4*size (B.P i) d)

def Covers (f : Fn M) (k b : N M) :=
  ∀ y, Printed f k b y → initial (fun i => initial (B.J i) B.width) B.roots y

theorem bound (h : B.Valid t d) :
    t*size (initial (fun i => initial (B.J i) B.width) B.roots) d ≤ 5*pow d :=
  timing_cost (P:=B.P) (J:=B.J) B.rp h.1 h.2.1 B.leaf B.family h.2.2.1 h.2.2.2
end Batch

/-- The integer floor of log₂(k), for positive k, is specified by a
    power-of-two band. The manuscript exponent is 4*(m+1)+4. -/
def RootExponent (k r : N M) :=
  ∃ m, pow m ≤ k ∧ k < pow (S m) ∧ r = 4*(S m)+4

theorem root_exponent (h : 0 < k) : ∃ r, RootExponent k r := by
  obtain ⟨i,l,u⟩ := group (a:=0) (by rw [zeroPow];exact one_le_of_pos h)
  exact ⟨_,_,l,u,rfl⟩

theorem root_price (a : RootExponent k t) (h : pow m ≤ k) :
    5*pow (S m+m) ≤ pow t := by
  obtain ⟨j,_,e,rfl⟩ := a
  have v : m ≤ j := (total m j).resolve_right fun z =>
    nlt (ll (mpow (Sle.mpr z)) h) e
  have l : (5:N M) ≤ 8 := slack 3 (by grind)
  apply ll (mul_rle l _)
  rw [←pow3,←powPlus]
  apply mpow
  obtain ⟨b,rfl⟩ := apart v
  rw [succ_add,succ_add,plus_eq]
  exact slack (2*m+4*b+4) (by grind)

def Timing (f : Fn M) :=
  ∀ k, 0 < k → ∀ b n, ∃ d r, ∃ B : Batch M, RootExponent k r ∧
    B.Valid (pow r) (n+d) ∧ B.Covers f k b

theorem timing_price (a : Inside f) (h : Enumerates f U) (e : Timing f) : Price U := by
  intro m k l n
  obtain ⟨b,c⟩ := finite_print a h k n
  obtain ⟨d,r,B,g,v,z⟩ := e k (tll (pow_pos _) l) b n
  have y := size_mono (stageR U k n) (sectionR (initialD B.family) B.roots)
    (plus n d) (fun x s => z x (c x s))
  have p := ll (mul_lle (pow r) y) (B.bound v)
  rw [size_scale (stageR _ _ _) (stageL _ _ _) _,←power_right,mul_eq,plus_eq,powPlus] at p
  have w := ll (mul_rle (root_price g l) _) p
  apply dropL (show 0 < (5:N M) from tll one_pos (slack (x:=1) (y:=5) 4 (by grind)))
  apply dropR (pow_pos d)
  rw [show ∀ a b c : N M, 5*a*(b*c) = 5*(a*b)*c from fun _ _ _ => by grind,
      show 5*(pow n*pow d) = 5*pow n*pow d by grind] at w
  exact w

theorem eventual_timing (z : MartinLof X Y) (a : Computes (IU823FO.bit X) f) (e : Timing f) :
    ∃ i, ∀ k, i ≤ k → ∀ b, ¬Printed f k b Y := by
  obtain ⟨U,h⟩ := represents a.1
  obtain ⟨i,w⟩ := eventual z a h (timing_price a.1 h e)
  refine ⟨i,?_⟩
  rintro k l b ⟨j,_,u,r,v⟩
  exact w k l ⟨u,(h _ _).mpr ⟨j,r⟩,v⟩
end Schedule

end MartinLR.Grid
