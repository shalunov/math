import Inverse
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

/-- Encode the involution of each auxiliary 60-letter alphabet by
switching its two-element factor. Address cp i (n+1) carries that bit.
Addresses cp i 0 are reserved for the other digits. R is the equality
code of the original label digits. -/
def mark (R : Real M) (i k : N M) :=
  if lo k = i then (if hi k = 0 then 0 else bit R (IU823FO.cut (hi k) 1)) else 0

def mask (R : Real M) (i : N M) := tape (mark R i)
def perm (R X : Real M) (i : N M) := Inverse.toggle X (mask R i)

theorem markD (r : RV A x) (a : Num A p) (b : Num A q) :
    Num A (fun z => mark (x z) (p z) (q z)) :=
  Num.cond (b.lo.eq a)
    (Num.cond (b.hi.eq (Num.const _)) (Num.const _) (r.bit.call (b.hi.cut (Num.const _))))
    (Num.const _)

theorem maskD (r : RV A x) (a : Num A p) :
    RV A (fun z => mask (x z) (p z)) :=
  FnV.tape (t:=fun z => mark (x z) (p z)) (markD r.up a.up (Num.norm (V.last A)))

theorem permD (r : RV A x) (v : RV A y) (a : Num A p) :
    RV A (fun z => perm (x z) (y z) (p z)) := toggleD v (maskD r a)

theorem mask_bit (R : Real M) (i k : N M) : bit (mask R i) k = mark R i k := by
  have v : Inside (mark R i) := graph_exists (markD (RV.const R) (Num.const _) (Num.norm (V.root M)))
  rw [mask,v.bit_tape,mark]
  split
  · split <;> simp
  simp

theorem mask_le (r : TLe R Y) (i : N M) : TLe (mask R i) Y :=
  ((Check.eq ident.left (kon i)).choose
    (ident.right.ifz (kon 0) (Computes.ap r (ident.right.cut (kon 1)))) (kon 0)).cong
      fun k => (mask_bit R i k).symm

theorem perm_le (r : TLe R Y) (v : TLe X Y) (i : N M) : TLe (perm R X i) Y :=
  toggle_le v (mask_le r i)

theorem perm_cancel (R X : Real M) (i : N M) : perm R (perm R X i) i = X :=
  toggle_cancel _ _

theorem perm_ae {D₀ : Real M → Prop} (R : Real M) (i : N M) (w : AE D₀) :
    AE (fun X => D₀ (perm R X i)) := fun k => flip_thin (mask R i) (w k)

theorem perm_fair {F : N M → Real M → Prop} (ad : AD M) (R : Real M)
    (d : ChoiceDef M F) (v : ∀ i, AE (F i)) :
    AE (fun X => ∀ i, F i (perm R X i)) :=
  all_fair (F:=fun i X => F i (perm R X i)) ad
    (fun i x => d i (permD (RV.const R) x i)) fun i => perm_ae R i (v i)

def place (i n : N M) := cp i (S n)

theorem earlier (i n : N M) : n < place i n := Sle.mp (cpR _ _)

theorem mask_at (R : Real M) (i n : N M) :
    bit (mask R i) (place i n) = bit R n := by
  have t : S n = plus 1 n := by rw [comm,plus_one]
  rw [mask_bit,mark,place,lo_cp,hi_cp,ite_eq_left rfl,ite_eq_right (sn _),t,cut_plus]

theorem mask_off (R : Real M) (n) (h : i ≠ j) :
    bit (mask R j) (place i n) = 0 := by
  rw [mask_bit,mark,place,lo_cp,ite_eq_right h]

theorem cross_bit (R X : Real M) (h : i ≠ j) (n : N M) :
    IU823FO.bx (bit (perm R X i) (place i n)) (bit (perm R X j) (place i n)) = bit R n := by
  rw [perm,perm,toggle_bit,toggle_bit,mask_at,mask_off R n h]
  have f (z : Real M) (a : N M) : IU823FO.bx (bit z a) 0 = bit z a := by
    unfold IU823FO.bx
    by_cases e : bit z a = 0 <;> simp [e,IU823FO.bool]
    simpa only [IU823FO.bool,ite_eq_right e] using (bit_bool z a)
  rw [f,bxc (bit X _),bxlaw,bit_bool]

/-- Any two positions on one side compute the label code, hence also
the common unpermuted digit tape. This works at all internal indices. -/
theorem pair_recovers (h : i ≠ j) (u : TLe (perm R X i) Y) (v : TLe (perm R X j) Y) :
    TLe R Y ∧ TLe X Y := by
  have t : Computes (bit Y) (place i) := (kon i).pair ident.succ
  have r : TLe R Y := ((Computes.ap u t).bx (Computes.ap v t)).cong (cross_bit R X h)
  exact ⟨r,perm_cancel R X i ▸ perm_le r u i⟩
end Directed
