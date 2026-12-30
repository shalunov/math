import B2MoveEarly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open IU16410.ZFCModel.Bank13B2
variable {J : V.obj → Prop} {i l r U L H F D : V.obj}

structure codedCut (V : ZFCModel.{0}) (I : V.obj → Prop) (U Par : V.obj) : Prop where
  data : ∃ (P : V.obj) (G : SharpTruthFrame V U Par),
    sharpLiteralSyntax V P G.C G.EL G.ER G.ML G.MR G.Mk G.Fl G.Fr G.Bdy ∧
    (∀ a, V.mem a G.E ↔ V.Map a V.omega U) ∧
    (∀ a, V.Map a V.omega U → ∃ T, typeTruth V G.C G.S a T) ∧
    ∀ φ, ∃ c, V.mem c G.C ∧ ∀ a, V.Map a V.omega U →
      (V.mem (V.ordered c a) G.S ↔ sharpClassSat V.mem I (sharpExternalEnv V a) φ)

theorem classElementary.table {I : V.obj → Prop}
    (d : classElementary V.mem (fun x => V.mem x U) I) (Par : V.obj) :
    codedCut V I U Par := by
  obtain ⟨P,G,_,_,s,_,r,_,_⟩ := sharp_native_parser_frame V U Par
  refine ⟨P,G,s,r,fun a _ => actual_type_section V G.C G.S a,?_⟩
  intro φ
  obtain ⟨c,m,t⟩ := sharp_ordinary_tarski G s 0 φ
  exact ⟨c,m,fun a p => (t _ ((r _).mpr p)).trans
    (d.2 _ (fun j => (p.2 _ (sharp_tag_natural V j)).1) φ)⟩

structure forcingTail (V : ZFCModel.{0}) (I J P : V.obj → Prop) (γ : V.obj) : Prop where
  ord : ∀ i, J i → V.Ordinal i ∧ V.mem γ i
  blocks : longBlocks V J
  good : goodAt V I J P
  cuts : ∀ i, J i → ∃ U, imageCut V I P i U ∧ ∀ Par, codedCut V I U Par

theorem groundGood.lift (h : groundGood V B J)
    (p : markedPacket M α X Y β f B T u τ ρ ξ) (g : Generic O S)
    {γ : (extension M g).obj} (o : (extension M g).Ordinal γ) :
    ∃ k, V.Ordinal k ∧
      forcingTail (extension M g) (sharpMarkedGenericImage M g B)
        (checkedTail M g J k) (packetValue M g T) γ := by
  obtain ⟨b,ob,rfl⟩ := sharp_original_no_new_ordinals M g _ o
  obtain ⟨k,e,t⟩ := p.early ob
  refine ⟨k,e.1,?_,h.blocks.move h.ord e.1 M g,
    h.reselect p (fun i j m => ⟨(e.2 i (h.ord _ j) m).1,(e.2 i (h.ord _ j) m).2.1⟩) g,?_⟩
  · rintro _ ⟨i,j,m,rfl⟩
    exact ⟨sharp_checked_ordinal M g (h.ord _ j),
      ((checkInclusion M g).mem _ _).mpr (t _ (h.ord _ j) m)⟩
  intro i j
  obtain ⟨U,z⟩ := h.cut p e g j
  exact ⟨U,z,z.2.2.2.table⟩

end IU13B2.Dyadic.InternalTree.Loom
