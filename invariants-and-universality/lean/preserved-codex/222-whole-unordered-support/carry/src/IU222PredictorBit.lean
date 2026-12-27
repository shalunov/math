import IU222MajorityCut
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M}
variable {G : M.obj} {T : N M → Real M → N M} {n b d j : N M}

def bestBit (P : Real M → Prop) (X Y : Real M → Real M) (b d : N M)
    (_i t : N M) (z : Real M) (w : N M) :=
  let j := block b d (lo w)
  let m := baseAt b d j
  let v := bestWord P X Y b d j (Cyl (unword w) m) (join z (tag t))
  look v (IU823FO.cut (lo w) m)

theorem best_predictor (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (b d : N M) : PredictorD M (bestBit P X Y b d) := by
  intro Γ A i t w z _ u v a
  let l := blockD (Num.const b) (Num.const d) a.lo
  let m := baseD (Num.const b) (Num.const d) l
  exact (bestD p x y b d l (cylD (unwordD a) m) (v.join (tagD u))).look (a.lo.cut m)

def HighBlock (P : Real M → Prop) (X Y : Real M → Real M) (b d j : N M)
    (r y : Real M) :=
  EventuallyAbove P X Y (digitTest X) (digitQuery b d j (digitWord b d j r))
    (Cyl r (baseAt b d j)) 1 (S 1) y

theorem highD (p : Region M P) (x : SignalD M X) (v : SignalD M Y)
    (b d : N M) {j : Γ → N M} {r y : Γ → Real M} (a : Num A j) (u : RV A r) (w : RV A y) :
    D A (fun z => HighBlock P X Y b d (j z) (r z) (y z)) := by
  let l := Num.const (A:=A) b
  let t := Num.const (A:=A) d
  let c := cylD (lettersD l t a u) t
  exact aboveD p x v (digitTests x) ((l.cp t).cp (a.cp c)) (cylD u (baseD l t a))
    (Num.const _) (Num.const _) w

theorem best_bit_at (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    {r z : Real M} {t q : N M}
    (a : HighBlock P X Y b d j r (join z (tag t))) (l : q < d) (i : N M) :
    bestBit P X Y b d i t z (Cyl r (site b d j q)) = bit r (site b d j q) := by
  have e := best_high ad p x y (u:=digitWord b d j r) ⟨_,rfl⟩ a
  have u : Cyl (unword (Cyl r (site b d j q))) (baseAt b d j) = Cyl r (baseAt b d j) :=
    cyl_eq ((rev (agreeCyl (unword_cyl _))).mono (leP _ _))
  have h : lo (Cyl r (site b d j q)) = site b d j q := lo_tab _ _
  simp only [bestBit,h,block_site l,u,e]
  rw [site,cut_plus,digitWord,Cyl,look_tab (bitIn _) l,letters_bit]
  rfl

def Late (P : Real M → Prop) (X Y : Real M → Real M) (b d : N M) (r y : Real M) :=
  ∃ j, ∀ i, j ≤ i → HighBlock P X Y b d i r y

theorem lateD (p : Region M P) (x : SignalD M X) (v : SignalD M Y)
    (b d : N M) : BinaryD M (Late P X Y b d) := by
  intro Γ A r y u w
  apply D.exN; apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le i).imp (highD p x v b d i u.up.up w.up.up)

/-- The supplied prefix is retained. A query only uses the complete blocks
strictly preceding its own block, even at a nonstandard bit position. -/
theorem late_accurate (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (l : 0 < d) {i : N M} {r : Real M}
    (a : Late P X Y b d r (received G T i r)) :
    ∃ k, Accurate G T (bestBit P X Y b d) i r k := by
  obtain ⟨j,t⟩ := a
  refine ⟨baseAt b d j,fun k h => ?_⟩
  have m : b ≤ k := ll (by simpa only [base_zero] using base_mono b d (zle j)) h
  obtain ⟨q,v,e⟩ := block_digit l m
  have c : j ≤ block b d k :=
    (total _ _).resolve_right (fun u => nlt h (tll
      (show k < baseAt b d (S (block b d k)) from (block_spec l b k).1)
      (base_mono _ _ (Sle.mpr u))))
  have u := best_bit_at ad p x y (z:=rep G r i) (t:=T i r) (t _ c) v i
  rw [← e] at u
  exact u

end IU222FO.Decode
