import Directed.FiniteRatio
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {T : N M → Real M → Real M}

def admitted (f : Fn M) (j i : N M) (X : Real M) (m l w v : N M) :=
  limited f j i v X m l ∧ Agree (sample w) (sample v) (lo w)

def charged (f : Fn M) (j i : N M) (X : Real M) (m l w : N M) :=
  gather (fun v x => admitted f j i X m l w v ∧ cell f j i v x) (S (lastWord j))

theorem admittedD (h : Inside f) (i : N M) (X : Real M) (m l w : N M) :
    SeqDef M (fun j => admitted f j i X m l w) := fun j v =>
  (limitedD h j (Num.const _) v (RV.const _) (Num.const _) (Num.const _)).and
    (agreeD (RV.const _) (sampleD v) (Num.const _))

theorem charged_local (f : Fn M) (j i : N M) (X : Real M) (m l w : N M) :
    Local (span f j) (charged f j i X m l w) :=
  gather_local (fun _ _ _ a t => ⟨t.1,cellL _ _ _ _ _ _ a t.2⟩) _

theorem chargedD (h : Inside f) (i : N M) (X : Real M) (m l w : N M) :
    ChoiceDef M (fun j => charged f j i X m l w) := by
  intro Γ A _ _ j x
  apply IU823FO.D.exN
  let v := Num.norm (V.last A)
  exact (v.lt ((FnV.fixed (lastWordPC (ident (o:=Null M))).1).call j).up.s).and
    (((admittedD h i X m l w j.up v)).and
      (cellD h j.up (Num.const i) v x.up))

theorem offered (h : viewAt f j i X = Cyl Y j) (b : lo w ≤ j)
    (o : Agree (sample w) Y (lo w)) (p : limited f j i (viewAt f j i X) Z m l) :
    charged f j i Z m l w X := by
  have q := (agreeCyl (sample_mem (Cyl Y j))).mono b
  refine ⟨Cyl Y j,ltS.mpr (level_le _ _ ⟨Y,rfl⟩),⟨?_,?_⟩,h⟩
  · rwa [h] at p
  exact fun d y => (o d y).trans (q d y)

theorem charged_budget (a : Fits f k T) (v : i < k) (X : Real M) (m l : N M)
    (b : lo w ≤ j) (u : plus b₀ l ≤ j)
    (p : Thin (tile (T i) w) (S (plus b₀ l))) :
    Thin (charged f j i X m l w) (plus b₀ l) := by
  apply (p.either (cheaper (a j) (monoS u))).sub
  rintro x ⟨z,_,⟨_,h⟩,e⟩
  apply or_iff_not_imp_right.mpr
  intro y
  have z₀ : z = Cyl (T i x) j := Eq.trans (Eq.symm e) ((not_not.mp y) i v)
  rw [z₀] at h
  have q := (agreeCyl (sample_mem (Cyl (T i x) j))).mono b
  exact fun d l => (h d l).trans (q d l).symm

theorem limited_budget (h : Inside f) (a : Fits f k T) (v : i < k)
    (X : Real M) (c : m ≤ j) (b : lo w ≤ j) (u : plus b₀ l ≤ j)
    (p : Thin (tile (T i) w) (S (plus b₀ l))) :
    Thin (onBlock (charged f j i X m l w) X m) (plus b₀ m) := by
  let G := charged f j i X m l w
  have d : Region M G := fun x => chargedD h i X m l w (Num.const j) x
  have r := charged_local f j i X m l w
  have q := clopen_price d r (charged_budget a v X m l b u p)
  apply clopen_thin (blockR d X m) (blockL r _ (ll c (leP _ _)))
  have g := ratio_union (l:=l) h j i X c (P:=admitted f j i X m l w)
    (fun z => admittedD h i X m l w (Num.const _) z) (fun _ t => t.1) (S (lastWord j))
  have e : onBlock G X m = gather
      (fun z => onBlock (fun x => admitted f j i X m l w z ∧ cell f j i z x) X m)
      (S (lastWord j)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨t,z,o,s⟩;exact ⟨z,o,t,s⟩
    rintro ⟨z,o,t,s⟩;exact ⟨t,z,o,s⟩
  rw [e,comm b₀,stretch_assoc]
  rw [comm b₀,stretch_assoc] at q
  exact ll (stretch_mono b₀ g) q

end Predictor

end Directed
