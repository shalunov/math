import SharpActualEMPointPool
import SharpActualEMMountedWords
import SharpActualEMUniformDef

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- This diagram records exactly the rooted codes true on each mounted word. -/
def sharpEMWordSection (V : ZFCModel.{0}) (C Words S α T : V.obj) : Prop :=
  V.Rel C Words T (fun c w => V.atPair S c (V.app α w))

private theorem emWordExact {C Words S α Y T : V.obj} (am : V.Map α Words Y) :
    V.Rel C Words T (fun c w => ∃ g, V.atPair α w g ∧ V.atPair S c g) ↔
      sharpEMWordSection V C Words S α T := by
  unfold sharpEMWordSection Rel
  refine and_congr Iff.rfl (forall_congr' fun c => forall_congr' fun w =>
    imp_congr_right fun _ => imp_congr_right fun hw => iff_congr Iff.rfl ?_)
  exact ⟨fun ⟨g,wg,cg⟩ => show V.atPair S c (V.app α w) from (map_at am wg).symm ▸ cg,
    fun cg => ⟨_,(am.2 _ hw).2,cg⟩⟩

theorem sharp_actual_em_word_section {Words α Y : V.obj}
    (am : V.Map α Words Y) (C S : V.obj) :
    ∃ T, sharpEMWordSection V C Words S α T := by
  obtain ⟨T,r⟩ := V.relate C Words (push α (V.env S))
    (fun s => ∃ g, V.atPair (s 2) (s 1) g ∧ V.atPair (s 3) (s 0) g) (by int16410)
  exact ⟨T,(emWordExact am).mp r⟩

/-- Both factors of the product are independent of the marked level
and of the block used to interpret the moving names. -/
theorem sharp_actual_em_word_pool (V : ZFCModel.{0}) (B γ : V.obj) :
    ∃ D, ∀ g Fixed Key Words Z α Y U C E S T,
      SharpEMMount V V.omega g γ B Fixed Key Words Z α Y →
      sharpEMTicketFrame V B U C E S →
      sharpEMWordSection V C Words S α T → V.mem T D := by
  obtain ⟨P,C₀,_,prod,_,codes,_,_⟩ :=
    sharp_grammar_decoder V V.omega (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨F,K,names,key⟩ := sharp_actual_em_alphabet V V.omega (V.succ γ) B
  obtain ⟨W,words⟩ := V.map_space V.omega K
  obtain ⟨X,cart⟩ := V.cartesian C₀ W
  refine ⟨V.power X,?_⟩
  rintro g Fixed Key Words Z α Y U C E S T m ⟨J,Q,syn,_,rfl,_,_⟩ theory
  have eq : Q = P := V.laws.ext _ _ fun z => (syn.1 z).trans (prod z).symm
  subst Q
  have cs : J.C = C₀ := V.laws.ext _ _ fun c => (syn.2.1 c).trans (codes c).symm
  have fs : Fixed = F := V.laws.ext _ _ fun x => (m.names x).trans (names x).symm
  subst Fixed
  have ks : Key = K := V.laws.ext _ _ fun z => (m.key z).trans (key z).symm
  subst Key
  apply (V.laws.power_spec _ _).mpr
  intro t ht
  obtain ⟨c,w,cc,ww,rfl⟩ := theory.1 _ ht
  exact (cart _).mpr ⟨c,w,cs ▸ cc,(words _).mpr ((m.words _).mp ww),rfl⟩

theorem sharp_actual_em_uniform_word_section (C Words S α T Y : Nat) :
    sharpEMUniform (fun V s => V.Map (s α) (s Words) (s Y) ∧
      sharpEMWordSection V (s C) (s Words) (s S) (s α) (s T)) := by
  have d : sharpEMUniform (fun V s => V.Map (s α) (s Words) (s Y) ∧
      V.Rel (s C) (s Words) (s T) (fun c w =>
        ∃ g, V.atPair (s α) w g ∧ V.atPair (s S) c g)) := by
    apply sharpEMUniform.both (sharpEMUniform.graph α Words Y)
    unfold Rel
    emUniformD
  exact d.congr fun _ _ => and_congr_right fun am => emWordExact am

end IU13B2.Dyadic.InternalTree.Loom
