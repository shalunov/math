import IU1772ResolveProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


/- Restriction of the original order to the fiber over the upper generic. -/
def over (P Q : InternalForcing M) (G : Set Q.Conditions) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ q ∈ G, ∃ b, p = pair q.val b) P.carrier

theorem over_iff {Q : InternalForcing M} {G : Set Q.Conditions} :
    p ∈ over P Q G ↔ p ∈ P.carrier ∧ ∃ q ∈ G, ∃ b, p = pair q.val b := mem_sep

theorem in_over (P Q : InternalForcing M) (B : GroundZF M)
    {G : Set Q.Conditions} (gen : Generic Q G) : over P Q G ∈ extension Q G := by
  have W := ground_space P B
  let R := pairSep (fun p q => ∃ b ∈ M, p = pair q b) P.carrier Q.carrier
  have m : R ∈ M := relation W P.carrier_mem Q.carrier_mem (two P.carrier_mem Q.carrier_mem) _
    (Test.pairIs W Slot.new.up Slot.new Slot.new.up.up).ex
  obtain ⟨Z,k⟩ := reify Q B P.carrier_mem m rel_sub
  have eq : over P Q G = Z.get G := by
    apply ZFSet.ext
    intro p
    rw [over_iff,k gen]
    constructor
    · rintro ⟨u,q,gq,b,rfl⟩
      have l := W.down (W.down P.carrier_mem u) (show ({q.val,b} : ZFSet.{u}) ∈ pair q.val b
        from mem_pair.mpr (.inr rfl))
      exact ⟨q,gq,rel_pair.mpr ⟨u,q.property,b,W.down l (mem_pair.mpr (.inr rfl)),rfl⟩⟩
    rintro ⟨q,gq,u⟩
    obtain ⟨l,_,b,_,e⟩ := rel_pair.mp u
    exact ⟨l,q,gq,b,e⟩
  rw [eq]
  exact (mem_extension Q G _).mpr ⟨_,Z.inside,Z.hereditary,rfl⟩

def quotient (P Q : InternalForcing M) (B : GroundZF M)
    {G : Set Q.Conditions} (gen : Generic Q G) : InternalForcing (extension Q G) := by
  have W := generic_space B gen
  have m := in_over P Q B gen
  have v := two (ground_subset_extension Q (B.basic.checkFragment Q) gen P.order_mem) m
  refine internal W m (fun p q => pair p q ∈ P.orderCode)
    (relation W m m v _ (Test.edge W Slot.new.up Slot.new (parameter v 0).up.up))
    (fun x h => P.refl ⟨x,(over_iff.mp h).1⟩) ?_
  exact fun x hx y hy z hz e k => P.trans (p := ⟨x,(over_iff.mp hx).1⟩)
    (q := ⟨y,(over_iff.mp hy).1⟩) (r := ⟨z,(over_iff.mp hz).1⟩) e k

variable (P Q : InternalForcing M) (B : GroundZF M) {Gu : Set Q.Conditions}
    (gu : Generic Q Gu)
local notation "Q₀" => quotient P Q B gu

def original (p : (Q₀).Conditions) : P.Conditions := ⟨p.val,(over_iff.mp p.property).1⟩

theorem le_iff {p q : (Q₀).Conditions} :
    (Q₀).le p q ↔ P.le (original P Q B gu p) (original P Q B gu q) :=
  rel_pair.trans ((and_iff_right p.property).trans (and_iff_right q.property))

def residual (G : Set P.Conditions) : Set (Q₀).Conditions :=
  {p | original P Q B gu p ∈ G}

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
