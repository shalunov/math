import B2ColumnCode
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

def columnMarked (V : ZFCModel.{0}) (A _U a : V.obj) := V.mem (V.app a V.empty) A

theorem columnRead.mark (G : SharpEMDecoder V) :
    ∃ L n e r, Program V G.P L n e r ∧ V.mem V.empty L ∧
      columnRead G L e V.empty (columnMarked V) := by
  obtain ⟨e,r,em,rm,gram,dec,tag⟩ := sharp_mark_root_program G.literal.1
  obtain ⟨L,n,il,nw,ln,reads⟩ :=
    sharp_rooted_literal_reads G.literal.1 em rm gram dec V.laws.infinity.1.1
  refine ⟨L,n,e,r,⟨G.literal.1,em,rm,gram,dec,nw,ln,
    fun _ _ _ ul rd => (reads _ _ _ ul rd).2.2⟩,il,?_⟩
  intro H m f g ext more A U C E S a fr am
  have eq := sharp_actual_em_internal_frame_codes G fr
  obtain ⟨J,P,syn,full,rfl,_,rfl⟩ := fr
  have c : V.mem (root V f g V.empty) J.C := by
    rw [eq]
    exact ext.code V.laws.infinity.1.1
  have row (h j) : sharpTagAt V f h V.empty j ↔ h = sharpTag V 4 ∧ j = V.empty := by
    rw [← more.reads _ _ _ il,tag]
    exact ⟨And.right,fun a => ⟨rfl,a⟩⟩
  have atomic (h) (d : h = sharpTag V 5 ∨ h = sharpTag V 6 ∨ h = sharpTag V 7)
      (j) (t : sharpTagAt V f h V.empty j) : False := by
    have h4 := ((row _ _).mp t).1
    rcases d with rfl|rfl|rfl <;> exact (by decide : _ ≠ (4 : Nat)) (sharp_tag_injective V h4)
  have atMark (k : Nat) (R : V.obj)
      (s : V.Rel J.C V.omega R (sharpRootRead V (sharpTag V k))) (j : V.obj) :
      V.atPair R (root V f g V.empty) j ↔ k = 4 ∧ j = V.empty := by
    have read (w : V.mem j V.omega) := (s.2 _ _ c w).trans
      ((sharp_literal_root_read V f g V.empty (sharpTag V k) j).trans (row _ _))
    exact ⟨fun a => let z := (read (sharp_rel_bound_cross s a).2).mp a
      ⟨sharp_tag_injective V z.1,z.2⟩,fun ⟨e,t⟩ => by
        subst k
        subst j
        exact (read V.laws.infinity.1.1).mpr ⟨rfl,rfl⟩⟩
  refine (sharp_root_atomic_truth J syn atomic c ((full _).mpr am)).trans ?_
  obtain ⟨_,_,el,_,ml,_,mk,_,_,_⟩ := syn
  constructor
  · rintro (⟨i,j,x,w,_,_,_⟩|⟨i,j,x,y,w,_,_,_,_⟩|⟨i,x,w,p,h⟩)
    · exact False.elim ((by decide : 0 ≠ 4) ((atMark 0 _ el _).mp w).1)
    · exact False.elim ((by decide : 2 ≠ 4) ((atMark 2 _ ml _).mp w).1)
    · obtain ⟨_,rfl⟩ := (atMark 4 _ mk _).mp w
      unfold columnMarked
      rw [map_at am p]
      exact h
  exact fun h => .inr (.inr ⟨_,_,(atMark 4 _ mk _).mpr ⟨rfl,rfl⟩,
    (am.2 _ V.laws.infinity.1.1).2,h⟩)

end IU13B2.Dyadic.InternalTree.Loom
