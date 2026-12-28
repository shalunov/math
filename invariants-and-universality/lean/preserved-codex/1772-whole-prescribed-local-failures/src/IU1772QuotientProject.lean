import IU1772QuotientGeneric
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def graph (M C U : ZFSet.{u}) :=
  pairSep (fun q p => split M q fun a _ => split M a fun x _ => x = p) C U

theorem graph_mem (W : Space M) (cm : C ∈ M) (um : U ∈ M) :
    graph M C U ∈ M := by
  have v := two cm um
  exact relation W cm um v _
    (splitTest W Slot.new.up (fun w a _ => split M a fun x _ => x = w.1)
      (splitTest W Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × _) x _ =>
        x = w.2.2.1) (Test.eq Slot.new.up Slot.new.up.up.up.up)))

variable (W : Space M) (P Q : InternalForcing M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ) (im : i ∈ M)
local notation "A₀" => together W P Q
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "F₁" => graph M C₁ (InternalForcing.carrier P)
variable {H : Set (Prefix.stage d im).Conditions}
local notation "Ga" => baseFilter A₀ Q₁ H
local notation "Gp" => front W P Q Ga

theorem parts (q : (Q₁).Conditions) :
    ∃ p : P.Conditions, ∃ b ∈ Q.carrier, ∃ f, q.val = pair (pair p.val b) f := by
  obtain ⟨a,m,f,_,rfl'⟩ := mem_prod.mp (bounded d q.property)
  obtain ⟨p,l,b,u,rfl⟩ := mem_prod.mp m
  exact ⟨⟨p,l⟩,b,u,f,rfl'⟩

theorem projects_iff {q : (Q₁).Conditions} {p : P.Conditions} :
    pair q.val p.val ∈ F₁ ↔ ∃ b ∈ Q.carrier, ∃ f, q.val = pair (pair p.val b) f := by
  rw [graph,rel_pair,and_iff_right q.property,and_iff_right p.property]
  obtain ⟨z,b,v,f,a⟩ := parts W P Q d im q
  have k := bounded d q.property
  rw [a] at k ⊢
  have fm := W.down (short_ground d) (pair_mem_prod.mp k).2
  have zm := W.down P.carrier_mem z.property
  have bm := W.down Q.carrier_mem v
  rw [split_iff,split_iff,and_iff_right (W.pairing zm bm),and_iff_right fm,
    and_iff_right zm,and_iff_right bm]
  exact ⟨fun e => ⟨_,v,f,by rw [e]⟩,fun ⟨_,_,_,h⟩ => (pair_inj.mp (pair_inj.mp h).1).1⟩

theorem over_front {q : (Q₁).Conditions} (h : q ∈ H)
    {p : P.Conditions} (s : pair q.val p.val ∈ F₁) : p ∈ Gp := by
  obtain ⟨a,u,f,r⟩ := (projects_iff W P Q d im (q := q) (p := p)).mp s
  exact ⟨a,u,⟨_,pair_mem_prod.mpr ⟨p.property,u⟩⟩,⟨q,h,f,r⟩,rfl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
end
