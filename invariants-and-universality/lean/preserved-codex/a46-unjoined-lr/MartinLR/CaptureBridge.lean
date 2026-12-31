import MartinLR.HypBridge
import MartinLR.UpperTest
import MartinLR.Recovery

/-! The order on hidden bits and the two named programs for the
finite-projection branch, with the whole output as lower oracle. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {y z t r A : Real M} {Γ : Type u} {C : Ctx M Γ} {X Y : Γ → Real M}
open FirstJump.Minima.Internal (evenPart UniformOpen)

def address {o : Real M} (p : Full o) : Recovery.AddressOrder M where
  lt := Hyp.Lt o
  defined := fun i j => Hyp.ltD (RV.const o) i j
  irrefl := p.1.1.2.1
  trans := fun {_ _ _} a b => p.1.1.2.2.1 _ _ _ a b
  compare := fun i j => or_iff_not_imp_left.mpr fun h =>
    p.1.1.2.2.2 i j (p.2.1 i) (p.2.1 j) h
  well := by
    rintro c ⟨i,q⟩
    obtain ⟨j,_,u,v⟩ := p.1.2 c ⟨i,p.2.1 i,q⟩
    exact ⟨j,u,v⟩

def suffixOrder (p : Full K) := address (bits_full p)

theorem address_least (p : Full o) :
    Recovery.Least (address p).Lex P a ↔ Marks.Minimum o P a :=
  ⟨fun h => ⟨h.1,fun i y b => h.2 y b i⟩,
   fun h => ⟨h.1,fun y b i => h.2 i y b⟩⟩

theorem address_mark (p : Full o) :
    Recovery.MarkAt (address p).Lex x a ↔ Marks.RandomMark x o a := by
  unfold Recovery.MarkAt Marks.RandomMark
  apply and_congr_right
  intro _
  exact exists_congr fun _ => and_congr effective_iff.symm (address_least p)

/-- This works for *every* hidden mark in the section, including the
one chosen by the shifted selection provider. -/
theorem suffix_reads (k : Full K) (p : Upper K x B)
    (h : Recovery.MarkAt (suffixOrder k).Lex (join x z) t) :
    TLe B (join x (join z t)) ∧ TLe (jump (jump B)) (join x (join z t)) := by
  have b := p.1.trans (join_l x z)
  have l := hierarchy_mono k.1 (join_l x z) b
  have q : Upper K (join x z) B := ⟨b,p.2.1.trans l,p.2.2.trans l⟩
  obtain ⟨u,v⟩ := Wang.all_marks k q ((address_mark (bits_full k)).mp h)
  have s : TLe (join (join x z) t) (join x (join z t)) :=
    join_le (join_le (join_l _ _) ((join_l _ _).trans (join_r _ _)))
      ((join_r _ _).trans (join_r _ _))
  exact ⟨u.trans s,v.trans s⟩

def Projected (o : Recovery.AddressOrder M) (F : Real M → M.obj) (x : Real M) :=
  ∃ m, Recovery.MarkAt (Recovery.Blocks LexLE o.Lex) x m ∧ Recovery.Witness F x m (evenPart m)

theorem captured_projection (k : Full K) (h : FixedCapture (Upper K) F x) :
    Projected (suffixOrder k) F x := by
  obtain ⟨A,B,z,e,_,_,v,lr,p,u⟩ := h
  obtain ⟨_,V,W,t,s,_,b,_,a⟩ := LR.upper_captured lr (TLe.refl B) u
  exact Recovery.extend_witness (suffixOrder k) p.mark e (uniform_of_le t) (uniform_of_le s)
    (fun n => (a n).1) (fun n => (a n).2) b (fun _ q => (suffix_reads k v q).1)

theorem captured_fields (ad : AD M) (dc : DC M) (f : DegreeMap F) (g : OnCone (Raises F))
    (k : Full K) (c : Cofinal (FixedCapture (Upper K) F)) :
    ∃ H E i g β C τ μ, Recovery.ProjectionData F (suffixOrder k) H E i g β C τ μ :=
  Recovery.shifted_majorants ad dc f g (suffixOrder k)
    (often_map c fun _ h => captured_projection k h)

end MartinLR
