import B2MarkedOpcode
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

open GuardedCode
variable {G : SharpEMDecoder V} {i j n m e r z E : V.obj}
variable {p q : V.obj → V.obj → V.obj → Prop}

def columnBody (G : SharpEMDecoder V) (L e i d : V.obj) :=
  ∀ {H m f g}, Program V G.P H m f g → Keeps V L e H f →
    ∀ {A U C E S a}, sharpEMTicketFrame V A U C E S → V.Map a V.omega U →
      (V.atPair S (root V f g i) a ↔ V.atPair S d a)

theorem columnBody.retain (G : SharpEMDecoder V) {d : V.obj} (h : V.mem d G.C) :
    ∃ L n e r i, Program V G.P L n e r ∧ V.mem i L ∧ columnBody G L e i d := by
  obtain ⟨e,r,i,em,rm,iw,rfl,dec,gram⟩ := (G.literal.2.1 _).mp h
  obtain ⟨L,n,il,nw,ln,reads⟩ := sharp_rooted_literal_reads G.literal.1 em rm gram dec iw
  have old : Program V G.P L n e r :=
    ⟨G.literal.1,em,rm,gram,dec,nw,ln,fun _ _ _ ul rd => (reads _ _ _ ul rd).2.2⟩
  refine ⟨_,_,_,_,_,old,il,?_⟩
  intro H m f g ext keep A U C E S a fr am
  have eq := sharp_actual_em_internal_frame_codes G fr
  obtain ⟨J,P,syn,full,rfl,_,rfl⟩ := fr
  have both (u : V.obj) (ul : V.mem u L) :
      V.mem (root V e r u) J.C ∧ V.mem (root V f g u) J.C := by
    rw [eq]
    exact ⟨old.code (old.index ul),ext.code (old.index ul)⟩
  obtain ⟨R,w,copy⟩ := sharp_same_frame_root_match J syn both nw keep.reads
    (fun _ _ _ ul rd => (reads _ _ _ ul rd).2)
  have b := (full _).mpr am
  exact (sharp_paired_frame_truth J J w (both _ il).1 (both _ il).2 b b (copy _ il)
    (fun _ _ _ => Iff.rfl)).symm

end IU13B2.Dyadic.InternalTree.Loom
