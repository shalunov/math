import YuSpecialize

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

theorem TapeMap.stageAt (dc : DC M) (u : TapeMap B x) (n : N M) (r : Real M) :
    Visible B (fun z => stage (x z) 0 n r) := by
  apply someN dc (R:=fun i z => lo i ≤ n ∧ Mark (x z) 0 i ∧ InCyl r i)
  · exact fun i a => (i.lo.le (Num.const _)).and
      ((markD (u.defn a) (Num.const _) i).and (inCylD (RV.const _) i))
  exact fun i => (fixed dc B _).both
    (((u.coord (cp 0 i)).congr (Q:=fun z => Mark (x z) 0 i) (fun _ => bit_one.symm)).both
      (fixed dc B _))

theorem maskExactD {r : Γ → Real M} (u : RV A r) (n : Num A i) (t : Num A j) :
    D A (fun z => ExactMask (j z) (i z) (stage (r z) 0 (i z))) := by
  apply D.allN
  let w := Num.norm (V.last A)
  exact (maskD t.up w).iff (hitD u.up (Num.const _) n.up w)

theorem TapeMap.mask (dc : DC M) (u : TapeMap B x) (t n : N M) :
    Visible B (fun z => ExactMask t n (stage (x z) 0 n)) := by
  apply everyN dc (R:=fun w z => Mask t w ↔ Hit (x z) 0 n w)
  · exact fun w a => (maskD (Num.const _) w).iff (hitD (u.defn a) (Num.const _) (Num.const _) w)
  intro w
  apply (fixed dc B _).iff
  exact ((fixed dc B (Level n w)).both (u.stageAt dc n (sample w))).congr
    fun z => slice_iff (stageL (x z) 0 n) _

theorem onesD (p : Num A i) : Num A (fun z => ones (i z)) :=
  (FnV.fixed (onesPC (M:=M) (fun _ => 0)).1).call p

theorem TapeMap.chargeTest (dc : DC M) (u : TapeMap B x) (n : N M)
    {P : N M → Prop} (d : LocalPred M P) :
    Visible B (fun z => P (charge (x z) 0 n)) := by
  let Q := fun t z => ExactMask t n (stage (x z) 0 n) ∧ P (ones t)
  have p : FamilyD Q := fun i a =>
    (maskExactD (u.defn a) (Num.const _) i).and (d (onesD i))
  apply (someN dc p (fun t => (u.mask dc t n).both (fixed dc B _))).congr
  intro z
  constructor
  · intro a
    obtain ⟨t,e⟩ := exact_mask (stageR (x z) 0 n) n
    exact ⟨t,e,by rwa [population e]⟩
  rintro ⟨t,e,h⟩
  rwa [← population e]

theorem TapeMap.cap (dc : DC M) (u : TapeMap B x) (k a : N M) :
    Visible B (fun z => Cap (x z) k a) := by
  apply everyN dc (R:=fun n z => stretch (charge (x z) 0 n) k ≤ stretch a n)
  · exact fun n r => (stretchD (chargeD (u.defn r) (Num.const _) n) (Num.const _)).le
      (stretchD (Num.const _) n)
  exact fun n => u.chargeTest dc n (P:=fun j => stretch j k ≤ stretch a n)
    (fun j => (stretchD j (Num.const _)).le (Num.const _))

theorem TapeMap.reaches (dc : DC M) (u : TapeMap B x) (k a n : N M) :
    Visible B (fun z => Reaches (x z) 0 k a n) :=
  u.chargeTest dc n (P:=fun j => stretch a n ≤ stretch j k)
    (fun j => (Num.const _).le (stretchD j (Num.const _)))

def Near (X : Real M) (k n : N M) :=
  ∃ a, Reaches X 0 k a n ∧ Cap X k (S a)

theorem nearD {r : Γ → Real M} (u : RV A r) (k : Num A i) (n : Num A j) :
    D A (fun z => Near (r z) (i z) (j z)) := by
  apply D.exN
  let t := Num.norm (V.last A)
  exact (reachesD u.up (Num.const _) k.up t n.up).and (capD u.up k.up t.s)

theorem near_exists (X : Real M) (k : N M) : ∃ n, Near X k n := by
  obtain ⟨_,_,_,_,h⟩ := fair_approximation X
  obtain ⟨_,_,_,_,_,⟨n,p⟩,v⟩ := h k
  exact ⟨n,_,p,v⟩

theorem TapeMap.near (dc : DC M) (u : TapeMap B x) (k n : N M) :
    Visible B (fun z => Near (x z) k n) := by
  apply someN dc (R:=fun a z => Reaches (x z) 0 k a n ∧ Cap (x z) k (S a))
  · exact fun a b => (reachesD (u.defn b) (Num.const _) (Num.const _) a (Num.const _)).and
      (capD (u.defn b) (Num.const _) a.s)
  exact fun a => (u.reaches dc k a n).both (u.cap dc k (S a))

end IU8114.Transport
