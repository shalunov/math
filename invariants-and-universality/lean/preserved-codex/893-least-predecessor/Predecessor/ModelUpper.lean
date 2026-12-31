import Predecessor.ModelSuccess

/-! The test over each actual forward output. Definability is proved
for the hit relation itself, with both output tapes allowed to vary. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}

open LeastPredecessor.Internal (enough pieces request piecesD piecesR piecesL samples_eventually
  requestD sample_count search_success cover cover_code cover_carries upperAt upper_avoid)
variable {l : N M}

open LeastPredecessor.Internal (trialD cheapD valid_decides valid)

def levels (A : Real M) (e w n : N M) (v z : Real M) :=
  upperAt (hi (hi e)) (lo e) (lo (hi e)) A v w n z

theorem commitD (A : Real M) (e w : N M) {I J P : Γ → N M}
    (n : Num C I) (j : Num C J) (p : Num C P) :
    D C (fun t => Machine.Smallest
      (valid (hi (hi e)) (lo e) (lo (hi e)) A w (I t) (J t)) (P t)) := by
  have q := (valid_decides (hi (hi e)) (lo e) (lo (hi e)) w (TLe.refl A)).commit
    ident.left ident.right.left ident.right.right
  simpa only [lo_cp,hi_cp] using q.localPred (n.cp (j.cp p))

theorem levelsD (A : Real M) (e w : N M) : EventD (levels A e w) := by
  intro Γ C I X Y i x y
  apply D.exN
  apply D.exN
  let t := (Num.norm (V.last C)).up
  let j := Num.norm (V.last C.up)
  apply D.and (j.lt t)
  apply D.exN
  let p := Num.norm (V.last C.up.up)
  let b := (RV.const A).join x.up.up.up
  let u := Num.const (hi (hi e)) (A:=C.up.up.up)
  exact (p.lt t.up).and ((commitD A e w i.up.up.up j.up p).and
    ((cheapD u b (i.up.up.up.add j.up.s) p.lo).and
      (trialD u b (sampleD p.lo.hi) p.lo.hi.lo p.lo.lo y.up.up.up)))

theorem carried (s : searches A e w n G) : Carries A G e w (levels A e w) n := by
  obtain ⟨t,D,d,l,p,u,h⟩ := cover_carries s
  exact carries_of_count d l (leQ _ _) ((count_iff t u).mpr p) h

theorem infinitely_many (ad : AD M) (g : OneGeneric A G) (p : NearFull (failure A G e) w) :
    ∃ r v z, Fails A G r (lo e) (lo (hi e)) (hi (hi e)) v z ∧
      ∀ i, ∃ j, i ≤ j ∧ levels A e w j v z :=
  generic_limsup ad g p (levelsD A e w) (searches_open A e w) (fun _ => carried)
    (fun i => ⟨i,refl _,searches_near ad p i⟩)

theorem no_failure (ad : AD M) (g : OneGeneric A G) (p : NearFull (failure A G e) w) : False := by
  obtain ⟨r,v,z,h,t⟩ := infinitely_many ad g p
  obtain ⟨i,l⟩ := upper_avoid (hi (hi e)) (lo e) (lo (hi e)) w h.2.2.2.1
  obtain ⟨j,u,s⟩ := t i
  exact l j u s

end LeastPred.Internal
