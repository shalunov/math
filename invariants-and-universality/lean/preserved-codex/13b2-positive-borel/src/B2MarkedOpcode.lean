import B2CrossingName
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

theorem columnRead.append_mark (pr : Program V G.P L n e r) :
    ∃ f g, Program V G.P (V.succ n) (V.succ n) f g ∧ Keeps V L e (V.succ n) f ∧
      columnRead G (V.succ n) f n (columnMarked V) := by
  have z := V.laws.infinity.1.1
  have t := emCompiler_sharp_tag_natural V 4
  have no := sharp_atomic_tag_not_child V (show 4 < 5 by decide)
  obtain ⟨x,y,s,k,b,_,_⟩ := pr.append t t z z z (sharp_mark_mask V) (fun _ => rfl)
    (fun h => (no h).elim) (fun h => (no h).elim)
  refine ⟨x,y,s,⟨pr.lift,k⟩,?_⟩
  intro H m f g ext more A U C E S a fr am
  have eq := sharp_actual_em_internal_frame_codes G fr
  obtain ⟨J,P,syn,full,rfl,_,rfl⟩ := fr
  have c : V.mem (root V f g n) J.C := eq.symm ▸ ext.code pr.bound
  have row (h j) : sharpTagAt V f h n j ↔ h = sharpTag V 4 ∧ j = V.empty :=
    ((more.reads _ _ _ (selfSucc _ _)).symm.trans (b _ _)).trans ⟨fun a => a.elim id id,Or.inl⟩
  have atom (h) (d : h = sharpTag V 5 ∨ h = sharpTag V 6 ∨ h = sharpTag V 7)
      (j) (p : sharpTagAt V f h n j) : False := by
    have h4 := ((row _ _).mp p).1
    rcases d with rfl|rfl|rfl <;> exact (by decide : _ ≠ (4 : Nat)) (sharp_tag_injective V h4)
  have addr (k : Nat) (R : V.obj)
      (s : V.Rel J.C V.omega R (sharpRootRead V (sharpTag V k))) (j : V.obj) :
      V.atPair R (root V f g n) j ↔ k = 4 ∧ j = V.empty := by
    have test (w : V.mem j V.omega) := (s.2 _ _ c w).trans
      ((sharp_literal_root_read V f g n (sharpTag V k) j).trans (row _ _))
    exact ⟨fun a => let d := (test (sharp_rel_bound_cross s a).2).mp a
      ⟨sharp_tag_injective V d.1,d.2⟩,fun ⟨e,q⟩ => by
        subst k
        subst j
        exact (test z).mpr ⟨rfl,rfl⟩⟩
  refine (sharp_root_atomic_truth J syn atom c ((full _).mpr am)).trans ?_
  obtain ⟨_,_,el,_,ml,_,mk,_,_,_⟩ := syn
  constructor
  · rintro (⟨i,j,x,w,_,_,_⟩|⟨i,j,x,y,w,_,_,_,_⟩|⟨i,x,w,p,h⟩)
    · exact False.elim ((by decide : 0 ≠ 4) ((addr 0 _ el _).mp w).1)
    · exact False.elim ((by decide : 2 ≠ 4) ((addr 2 _ ml _).mp w).1)
    · obtain ⟨_,rfl⟩ := (addr 4 _ mk _).mp w
      unfold columnMarked
      rwa [map_at am p]
  exact fun h => .inr (.inr ⟨_,_,(addr 4 _ mk _).mpr ⟨rfl,rfl⟩,(am.2 _ z).2,h⟩)

end IU13B2.Dyadic.InternalTree.Loom
