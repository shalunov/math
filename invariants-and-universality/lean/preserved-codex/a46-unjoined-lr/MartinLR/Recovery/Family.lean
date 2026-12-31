import MartinLR.Recovery.Stopping
import FirstJump.Internal.Shifted.Fair
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart
variable {R : Real M → Real M → Prop} {F : Real M → M.obj} {B E : Real M}
variable {H : Real M → Prop} {o : AddressOrder M}
variable {p q u v : Γ → Real M} {a₀ : Γ → N M}

theorem envelopeD (d : Region M H) (a : RV A p) (t : RV A q) (z : RV A u) :
    D A (fun l => Envelope (p l) (q l) H (u l)) := by
  apply D.exR
  let w := RV.view (V.last A)
  exact ((namesVarD t.up w).and (KvarD a.up t.up (evenD w))).and
    (d ((a.up.join w).join z.up))

theorem leastD (o : AddressOrder M) (d : Region M H) (a : RV A p) (t : RV A q) (z : RV A u) :
    D A (fun l => Least (Blocks LexLE o.Lex) (Envelope (p l) (q l) H) (u l)) := by
  apply D.and (envelopeD d a t z)
  apply allR
  let w := RV.view (V.last A)
  exact (envelopeD d a.up t.up w).imp (blocksD lexD o.lexD z.up w)

def Inner (b B m t r : Real M) (d : N M) :=
  Regular B t ∧ MartinLof (present b B t) m ∧
    NearFull (ProjectedRow b B m (evenPart m) r (lo d)) (hi d)

theorem innerD {y : Γ → Real M} (a : RV A p) (t : RV A q) (z : RV A u)
    (s : RV A v) (r : RV A y) (i : Num A a₀) :
    D A (fun l => Inner (p l) (q l) (u l) (v l) (y l) (a₀ l)) := by
  apply D.and (regularVarD t s)
  apply D.and (mlD (presentVarD a t s) z)
  apply nearFullD (P:=fun l => ProjectedRow (p l) (q l) (u l) (evenPart (u l))
    (y l) (lo (a₀ l))) i.hi
  let w := RV.view (V.last A.up.up)
  exact (regularVarD t.up.up.up w).and
    (testsD (r.up.up.up.join w) ((presentVarD a.up.up.up t.up.up.up w).join z.up.up.up)
      (evenD z.up.up.up) i.lo.up.up.up)

def Decode (H : Real M → Prop) (E : Real M) (o : AddressOrder M) (y b B t m : Real M) :=
  y = present b B t ∧ sectionAt E b B ∧ Least (Blocks LexLE o.Lex) (Envelope b B H) m

def FitsFamily (H : Real M → Prop) (E : Real M) (o : AddressOrder M) (i : N M)
    (y r : Real M) := ∃ b B t m, Decode H E o y b B t m ∧ Inner b B m t r i

theorem decodeD {y : Γ → Real M} (E : Real M) (o : AddressOrder M) (d : Region M H)
    (w : RV A y) (a : RV A p) (t : RV A q) (s : RV A v) (z : RV A u) :
    D A (fun l => Decode H E o (y l) (p l) (q l) (v l) (u l)) :=
  (Representation.eqD w (presentVarD a t s)).and
    ((sectionD E a t).and (leastD o d a t z))

theorem fitsD (E : Real M) (o : AddressOrder M) (d : Region M H) :
    DefCollection M (FitsFamily H E o) := by
  intro Γ A i x r n a v
  unfold FitsFamily
  apply D.exR
  apply D.exR
  apply D.exR
  apply D.exR
  let b := (RV.view (V.last A)).up.up.up
  let B := (RV.view (V.last A.up)).up.up
  let t := (RV.view (V.last A.up.up)).up
  let m := RV.view (V.last A.up.up.up)
  exact (decodeD E o d a.up.up.up.up b B t m).and
    (innerD b B m t v.up.up.up.up n.up.up.up.up)

theorem select_events (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness F y m (evenPart m))) :
    ∃ H E i g, (∃ x, EffectivelyClosed x H) ∧ Codes E ∧
      Selected (InCollection F (FitsFamily H E o) i) g := by
  obtain ⟨E,e⟩ := codes_exist M
  obtain ⟨H,a,h⟩ := first_projection ad dc f growth o c
  have z := (h a (TLe.refl _)).1
  have k : FirstJump.Internal.Shifted.Cofinal
      (fun y => ∃ i, InCollection F (FitsFamily H E o) i y) := by
    intro x
    let b := join a x
    obtain ⟨B,l⟩ := e.sections ad b
    obtain ⟨m,q,j⟩ := (h b (join_l _ _)).2 B (section_coordinates _ _ _ l)
    obtain ⟨t,w⟩ := j.exists_mem
    obtain ⟨r,v⟩ := f.2.1 (present b B t)
    obtain ⟨i,g,p⟩ := w.2.2 r v
    refine ⟨_,(join_r _ _).trans (join_l _ _),cp i g,r,v,b,B,t,m,⟨rfl,l,q⟩,
      w.1,w.2.1.1,?_⟩
    rw [lo_cp,hi_cp]
    exact p
  obtain ⟨i,g,l⟩ := select_degree ad dc f (fitsD E o (ec_region z)) k
  exact ⟨H,E,i,g,⟨_,z⟩,e,l⟩

end MartinLR.Recovery
