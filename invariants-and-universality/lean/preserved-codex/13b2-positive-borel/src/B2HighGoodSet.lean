import B2HighVertical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {κ δ i j n m J E G d e w z : V.obj}

def highGood (V : ZFCModel.{0}) (w κ B X J : V.obj) :=
  (∃ O, V.Ordinal κ ∧ sharpEMCanonicalAt V B κ X O) ∧ V.sub J κ ∧
    (∀ i, V.mem i J → highVertical V B X i) ∧
    (∀ i, V.mem i J → highHorizontal V w B X J i)

theorem highGood.form (w κ B X J : Nat) :
    sharpEMUniform (fun V s => highGood V (s w) (s κ) (s B) (s X) (s J)) := by
  unfold highGood
  repeat first
    | apply sharpEMUniform.canonicalAt
    | apply highVertical.form
    | apply highHorizontal.form
    | apply sharpEMUniform.sub
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.both
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

theorem highGood.read (o : V.Ordinal κ) :
    highGood V V.omega κ B X J ↔ goodMarkedSet V κ B X J := by
  constructor
  · rintro ⟨⟨_,_,p⟩,a,b,c⟩
    exact ⟨sharp_actual_em_order_last p,a,
      fun _ h => (highVertical.read (ord_mem o (a _ h))).mp (b _ h),
      fun _ h => highHorizontal.read.mp (c _ h)⟩
  intro p
  obtain ⟨O,t,_⟩ := sharp_actual_em_canonical_at o p.level
  exact ⟨⟨O,o,t⟩,p.ordinals,
    fun _ h => (highVertical.read (ord_mem o (p.ordinals _ h))).mpr (p.cuts _ h),
    fun _ h => highHorizontal.read.mpr (p.tails _ h)⟩
  
def highLarge (V : ZFCModel.{0}) (w κ : V.obj) :=
  ∀ B, V.sub B κ → ∃ X J, highGood V w κ B X J ∧ V.AtMost κ J

theorem highLarge.form (w κ : Nat) :
    sharpEMUniform (fun V s => highLarge V (s w) (s κ)) := by
  unfold highLarge IU16410.Sets.AtMost
  repeat first
    | apply highGood.form
    | apply sharpEMUniform.injection
    | apply sharpEMUniform.sub
    | apply sharpEMUniform.both
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

theorem highLarge.read (o : V.Ordinal κ) :
    highLarge V V.omega κ ↔ sizeKappaGood V κ :=
  forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (highGood.read o) Iff.rfl

end IU13B2.Dyadic.InternalTree.Loom
