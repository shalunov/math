import Directed.Coins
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

/-- A cyclic tape is represented by the graph of its digit function. -/
def At (X : Real M) (n v : N M) :=
  ∀ k, bit X (cp n k) = 1 ↔ k = v

def Difference (q : N M) (h U V : Real M) :=
  ∀ n, ∃ a b c, a < q ∧ b < q ∧ c < q ∧ At U n a ∧ At V n b ∧ At h n c ∧
    (plus b c = a ∨ plus b c = plus a q)

theorem atD (a : RV A x) (b : Num A p) (c : Num A q) :
    D A (fun w => At (x w) (p w) (q w)) := by
  apply D.allN
  let k := Num.norm (V.last A)
  exact ((bitD a.up (b.up.cp k)).eq (Num.const _)).iff (k.eq c.up)

theorem differenceD {h : Γ → Real M} (t : Num A p) (g : RV A h) (a : RV A x) (b : RV A y) :
    D A (fun w => Difference (p w) (h w) (x w) (y w)) := by
  apply D.allN
  apply D.exN
  apply D.exN
  apply D.exN
  let n := (Num.norm (V.last A)).up.up.up
  let i := (Num.norm (V.last A.up)).up.up
  let j := (Num.norm (V.last A.up.up)).up
  let k := Num.norm (V.last A.up.up.up)
  let q := t.up.up.up.up
  exact (i.lt q).and ((j.lt q).and ((k.lt q).and
    ((atD a.up.up.up.up n i).and ((atD b.up.up.up.up n j).and
      ((atD g.up.up.up.up n k).and (((j.add k).eq i).or ((j.add k).eq (i.add q))))))))

theorem sharedD {h : Γ → Real M} (t : Num A p) (g : RV A h) (a : RV A x) (b : RV A y) :
    D A (fun w => Shared (Difference (p w) (h w)) (x w) (y w)) := by
  apply D.neg
  apply aeD (P:=fun z e => ¬Pays (Difference (p z) (h z)) (x z) (y z) e)
  apply D.neg
  apply D.exR
  apply D.exR
  let e := (RV.view (V.last A.up.up)).up.up
  let u := (RV.view (V.last A.up.up.up)).up
  let v := RV.view (V.last A.up.up.up.up)
  exact (D.TLe u (a.up.up.up.up.up.join e)).and
    ((D.TLe v (b.up.up.up.up.up.join e)).and (differenceD t.up.up.up.up.up g.up.up.up.up.up u v))

/-- The sampler index is the chosen partial computable conversion
from a fair tape to a uniform cyclic tape of the specified radix. -/
def Sample (P : Real M) (e : N M) (h : Real M) :=
  ∃ r, MartinLof P r ∧ Finite.Implements r e (bit h)

def Spec (P D₀ X W : Real M) (q e : N M) :=
  ∃ h, TLe h D₀ ∧ Sample P e h ∧ Shared (Difference q h) X W

theorem spec_programs (ad : AD M) :
    Spec P R X W k e ↔ ∃ h, TLe h R ∧ Sample P e h ∧
      ∃ i j, ¬AE (fun E => ¬Trial (Difference k h) X W i j E) := by
  apply exists_congr
  intro h
  have d : BiRegion M (Difference k h) :=
    fun u v => differenceD (Num.const _) (RV.const _) u v
  rw [shared_iff ad d]

theorem spec_mono (r : TLe R Z) (a : TLe X U) (b : TLe W V) :
    Spec P R X W k e → Spec P Z U V k e :=
  fun ⟨h,d,s,c⟩ => ⟨h,d.trans r,s,shared_mono c a b⟩

def Remains (X W R : Real M) (n : N M) (Y : Real M) :=
  let L := Difference (lo n) (Program.readout R (hi n))
  Shared L (join X Y) (join W Y) → Shared L X W

theorem remainsD (X W R : Real M) : ChoiceDef M (Remains X W R) := by
  intro Γ A n x k a
  let g := Program.readoutD (RV.const R) k.hi
  exact (sharedD k.lo g ((RV.const X).join a) ((RV.const W).join a)).imp
    (sharedD k.lo g (RV.const X) (RV.const W))

theorem certain {F : Real M → Prop} (h : ∀ x, F x) : AE F :=
  (random_ae (tape (fun _ : N M => 0))).mono fun x _ => h x

/-- All radices and all sampler programs simultaneously. The label
parameter is fixed before the fresh common coin is sampled. -/
theorem spectrum_fresh (ad : AD M) (P R X W : Real M) :
    AE (fun Y => ∀ k e, Spec P R (join X Y) (join W Y) k e ↔ Spec P R X W k e) := by
  have a (n : N M) : AE (Remains X W R n) := by
    let L := Difference (lo n) (Program.readout R (hi n))
    by_cases v : Shared L X W
    · exact certain fun _ _ => v
    exact (fresh_no_pay ad (fun u t => differenceD (Num.const _) (RV.const _) u t) v).mono
      fun _ h g => (h g).elim
  apply (all_fair ad (remainsD X W R) a).mono
  intro Y g k e
  refine ⟨?_,spec_mono (TLe.refl _) (join_l _ _) (join_l _ _)⟩
  rintro ⟨h,l,t,u⟩
  obtain ⟨i,c⟩ := below_index l
  have b := g (cp k i)
  simp only [Remains,lo_cp,hi_cp,c] at b
  exact ⟨h,l,t,b u⟩
end Directed
