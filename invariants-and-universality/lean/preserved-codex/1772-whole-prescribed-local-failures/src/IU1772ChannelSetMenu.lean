import IU1772ChannelSetTicket
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P Q : ZFSet.{u}}
def Offered (W : Space M) (φ : Sentence) (P Q A O C n t X U H χ V J s R T B₀ i Z : ZFSet.{u}) :=
  split M i fun j D => ∃ K ∈ M, pair j K ∈ B₀ ∧ Ticket W φ P Q A O C n t X U H χ V J s R T j K D Z

def Catalogue (W : Space M) (φ : Sentence) (P Q A O C n t X U H χ V J s R T B₀ e Ω S : ZFSet.{u}) :=
  S ⊆ prod (prod e Ω) (prod (prod t t) A) ∧
    ∀ i ∈ prod e Ω, ∃ Z ∈ M, Z = fiber (prod (prod t t) A) S i ∧
      Offered W φ P Q A O C n t X U H χ V J s R T B₀ i Z

section
variable {α : Type (u+1)} {ctx : Env M α} {P Q A O C n t X U H χ V J s R T B₀ i Z e Ω S : α → ZFSet.{u}}
def offeredTest (W : Space M) (B : GroundZF M) (φ : Sentence) (r : labels ctx)
    (hP : Slot ctx P) (hQ : Slot ctx Q) (hA : Slot ctx A) (hO : Slot ctx O) (hC : Slot ctx C) (hn : Slot ctx n) (ht : Slot ctx t) (hX : Slot ctx X) (hU : Slot ctx U) (hH : Slot ctx H) (hχ : Slot ctx χ) (hV : Slot ctx V) (hJ : Slot ctx J) (hs : Slot ctx s) (hR : Slot ctx R) (hT : Slot ctx T) (hB₀ : Slot ctx B₀) (hi : Slot ctx i) (hZ : Slot ctx Z) :
    Test ctx (fun v => Offered W φ (P v) (Q v) (A v) (O v) (C v) (n v) (t v) (X v) (U v) (H v) (χ v) (V v) (J v) (s v) (R v) (T v) (B₀ v) (i v) (Z v)) :=
  splitTest W hi (fun v j D => ∃ K ∈ M, pair j K ∈ B₀ v ∧ Ticket W φ (P v) (Q v) (A v) (O v) (C v) (n v) (t v) (X v) (U v) (H v) (χ v) (V v) (J v) (s v) (R v) (T v) j K D (Z v))
    ((Test.edge W Slot.new.up.up Slot.new hB₀.up.up.up).and
      (ticketTest W B φ r.up.up.up hP.up.up.up hQ.up.up.up hA.up.up.up hO.up.up.up hC.up.up.up hn.up.up.up ht.up.up.up hX.up.up.up hU.up.up.up hH.up.up.up hχ.up.up.up hV.up.up.up hJ.up.up.up hs.up.up.up hR.up.up.up hT.up.up.up Slot.new.up.up Slot.new Slot.new.up hZ.up.up.up)).ex

def catalogueTest (W : Space M) (B : GroundZF M) (φ : Sentence) (r : labels ctx)
    (hP : Slot ctx P) (hQ : Slot ctx Q) (hA : Slot ctx A) (hO : Slot ctx O) (hC : Slot ctx C) (hn : Slot ctx n) (ht : Slot ctx t) (hX : Slot ctx X) (hU : Slot ctx U) (hH : Slot ctx H) (hχ : Slot ctx χ) (hV : Slot ctx V) (hJ : Slot ctx J) (hs : Slot ctx s) (hR : Slot ctx R) (hT : Slot ctx T) (hB₀ : Slot ctx B₀) (he : Slot ctx e) (hΩ : Slot ctx Ω) (hS : Slot ctx S) :
    Test ctx (fun v => Catalogue W φ (P v) (Q v) (A v) (O v) (C v) (n v) (t v) (X v) (U v) (H v) (χ v) (V v) (J v) (s v) (R v) (T v) (B₀ v) (e v) (Ω v) (S v)) := by
  let Prop₀ (v : α) (d y : ZFSet.{u}) := S v ⊆ prod d y ∧ ∀ i ∈ d, ∃ Z ∈ M,
    Z = fiber y (S v) i ∧ Offered W φ (P v) (Q v) (A v) (O v) (C v) (n v) (t v) (X v) (U v) (H v) (χ v) (V v) (J v) (s v) (R v) (T v) (B₀ v) i Z
  refine onProd W he hΩ (fun v d => Prop₀ v d (prod (prod (t v) (t v)) (A v))) ?_
  refine onProd W ht.up ht.up (fun v x => Prop₀ v.2 v.1 (prod x (A v.2))) ?_
  refine onProd W Slot.new hA.up.up (fun v y => Prop₀ v.2.2 v.2.1 y) ?_
  exact (Test.every W hS.up.up.up (Test.prod W Slot.new.up.up.up Slot.new.up Slot.new)).and
    (Test.every W Slot.new.up.up
      ((fiberTest W Slot.new.up.up hS.up.up.up.up.up Slot.new.up Slot.new).and
        (offeredTest W B φ r.up.up.up.up.up hP.up.up.up.up.up hQ.up.up.up.up.up hA.up.up.up.up.up hO.up.up.up.up.up hC.up.up.up.up.up hn.up.up.up.up.up ht.up.up.up.up.up hX.up.up.up.up.up hU.up.up.up.up.up hH.up.up.up.up.up hχ.up.up.up.up.up hV.up.up.up.up.up hJ.up.up.up.up.up hs.up.up.up.up.up hR.up.up.up.up.up hT.up.up.up.up.up hB₀.up.up.up.up.up Slot.new.up Slot.new)).ex)
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end
