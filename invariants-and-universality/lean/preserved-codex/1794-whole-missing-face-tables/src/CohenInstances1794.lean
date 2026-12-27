import OrdinaryResult1794

/-! Every given ground coding of the indicated Add forcing, and in addition the finite graph coding produced from K alone. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {Θ : Obj.{u}}

def EveryAdd (V K : Obj.{u}) (Z : Obj.{u} → Obj.{u} → Obj.{u} → Prop) :=
  ∀ (κ : Cardinal.{u+1}) (v : Carrier κ → Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u})
    (k : Add κ → Obj.{u}) (C R H g : Obj.{u}), C ∈ V → R ∈ V → OrderCode C R k →
    SetGeneric V C R g → CohenBits V K omegaCode H k v w → Z C R g

def CohenAt (V K : Obj.{u}) (Z : Obj.{u} → Obj.{u} → Obj.{u} → Prop) :=
  EveryAdd V K Z ∧
    ∃ (κ : Cardinal.{u+1}) (v : Carrier κ → Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u}),
      Enumeration K v ∧ Enumeration omegaCode w ∧ finiteConditions v w ∈ V ∧
        ∃ R ∈ V, OrderCode (finiteConditions v w) R (graphKey v w) ∧
          (∃ H, CohenBits V K omegaCode H (graphKey v w) v w) ∧
          ∀ g, SetGeneric V (finiteConditions v w) R g → Z (finiteConditions v w) R g

theorem Ground.cohen_at (d : Ground V) (hk : K ∈ V) (ho : omegaCode ∈ K)
    {Z : Obj.{u} → Obj.{u} → Obj.{u} → Prop} (all : EveryAdd V K Z) : CohenAt V K Z := by
  obtain ⟨κ,v,w,a,b,hc,_,hr,o,_,bits⟩ := d.cohen_presentation hk ho
  exact ⟨all,κ,v,w,a,b,hc,_,hr,o,⟨_,bits⟩,fun _ gen => all _ _ _ _ _ _ _ _ hc hr o gen bits⟩

theorem general_cohen_17_9_4 (d : Ground V) (coll : Collection V)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (un : omegaCode ∈ M) (b : BethOmega V M Θ) :
    CohenAt V K (fun C R g => OrdinaryResult V C R g K Q Θ ∧ SetInitial (byNames V C g) Θ) := by
  apply d.cohen_at s.ground (s.ordinal.trans s.short un)
  intro κ v w k C R H g hc hr o gen bits
  have l : Context V C R g (regular (Add κ)) k := ⟨d,hc,hr,o,cohen_reflects κ,gen⟩
  have p := l.producer coll denseRegular
  exact ⟨p.ordinary_result s q un b (cohen_faces_17_9_4 d coll hc hr o gen bits s q cf un b),
    bits.bound_initial p s.ground un b⟩

theorem fixed_cohen_17_9_4 (d : Ground V) (coll : Collection V)
    (gch : GroundGCH V) (a : LimitAleph V M K) (b : AlephOmega V M Θ)
    (hq : Q ∈ V) (oq : OrdinalDomain Q) (next : NextInitial V K Q) :
    CohenAt V K (fun C R g => OrdinaryResult V C R g K Q Θ ∧ FixedConclusion V C R g M K Q Θ) := by
  apply d.cohen_at a.ground (a.ordinal.trans a.index b.1.1)
  intro κ v w k C R H g hc hr o gen bits
  have l : Context V C R g (regular (Add κ)) k := ⟨d,hc,hr,o,cohen_reflects κ,gen⟩
  have p := l.producer coll denseRegular
  have u := jump_faces_17_9_4 d coll hc hr o gen bits gch a b hq oq next
  exact ⟨p.ordinary_result (a.data d gch) (a.power gch b.1 hq oq next) b.1.1
    (b.beth d gch) u.faces,u⟩

end IU1794.Extension.Internal.Ordinary.Total
end
