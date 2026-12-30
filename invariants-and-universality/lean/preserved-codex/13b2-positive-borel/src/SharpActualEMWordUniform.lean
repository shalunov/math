import SharpActualEMMountedWords
import SharpActualEMUniformCanonical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

abbrev sharpEMWordMount (V : ZFCModel.{0}) (g γ A Fixed Key Words Z α Y : V.obj) :=
  SharpEMMount V V.omega g γ A Fixed Key Words Z α Y

/-- A literal graph test for the mount. The moving word g has a separate
map certificate wherever the test is used to read an application. -/
def sharpEMWordMountGraph (V : ZFCModel.{0}) (g γ A Fixed Key Words Z α Y : V.obj) : Prop :=
  ∃ o z one top, o = V.omega ∧ z = V.empty ∧ one = V.succ z ∧ top = V.succ γ ∧
    (∀ x, V.mem x Fixed ↔ V.mem x top ∨ x = A) ∧
    (∀ t, V.mem t Key ↔ (∃ i, V.mem i o ∧ t = V.ordered z i) ∨
      (∃ x, V.mem x Fixed ∧ t = V.ordered one x)) ∧
    (∀ w, V.mem w Words ↔ V.Map w o Key) ∧
    (∀ x, V.mem x Z ↔ V.mem x Fixed ∨ ∃ i, V.mem i o ∧ V.atPair g i x) ∧
    V.Map α Words Y ∧
    (∀ w n i t a v, V.mem w Words → V.mem n o → V.mem i o → t = V.ordered z i →
      V.atPair w n t → V.atPair α w a → V.atPair g i v → V.atPair a n v) ∧
    (∀ w n x t a, V.mem w Words → V.mem n o → V.mem x Fixed → t = V.ordered one x →
      V.atPair w n t → V.atPair α w a → V.atPair a n x) ∧
    ∀ a, V.Map a o Z ↔ ∃ w, V.mem w Words ∧ V.atPair α w a

theorem sharp_actual_em_uniform_word_mount_graph (g γ A Fixed Key Words Z α Y : Nat) :
    sharpEMUniform (fun V s => sharpEMWordMountGraph V (s g) (s γ) (s A)
      (s Fixed) (s Key) (s Words) (s Z) (s α) (s Y)) := by
  unfold sharpEMWordMountGraph
  repeat first | apply sharpEMUniform.uni_em_ticket_omega_def
               | apply sharpEMUniform.uni_em_ticket_zero_def
               | apply sharpEMUniform.succEq | apply sharpEMUniform.graph
               | apply sharpEMUniform.orderedEq | apply sharpEMUniform.atPair
               | apply sharpEMUniform.atom | apply sharpEMUniform.equal
               | apply sharpEMUniform.both | apply sharpEMUniform.either
               | apply sharpEMUniform.iff | apply sharpEMUniform.imp
               | apply sharpEMUniform.some | apply sharpEMUniform.every

variable {V : ZFCModel.{0}} {g γ A Fixed Key Words Z α Y : V.obj}

/-- The input graph guard is needed only for the moving entries. The
fullness clause provides the other map certificates internally. -/
theorem sharp_actual_em_word_mount_graph_exact (gm : V.Map g V.omega Z) :
    sharpEMWordMountGraph V g γ A Fixed Key Words Z α Y ↔
      SharpEMMount V V.omega g γ A Fixed Key Words Z α Y := by
  have move (i x : V.obj) (io : V.mem i V.omega) :
      V.atPair g i x ↔ V.app g i = x :=
    ⟨map_at gm,fun e => e ▸ (gm.2 _ io).2⟩
  have mounted (m : V.Map α Words Y) (w a : V.obj) (ww : V.mem w Words) :
      V.atPair α w a ↔ V.app α w = a :=
    ⟨map_at m,fun e => e ▸ (m.2 _ ww).2⟩
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,rfl,rfl,names,key,words,seed,m,mov,fix,full⟩
    refine ⟨names,key,words,?_,m,?_,?_,?_⟩
    · exact fun x => (seed x).trans (or_congr Iff.rfl
        (exists_congr fun i => and_congr_right (move i x)))
    · intro w n i ww nw io wi
      have wa := (m.2 _ ww).2
      have am := (full _).mpr ⟨w,ww,wa⟩
      exact map_at am (mov _ _ _ _ _ _ ww nw io rfl wi wa (gm.2 _ io).2)
    · intro w n x ww nw xf wx
      have wa := (m.2 _ ww).2
      have am := (full _).mpr ⟨w,ww,wa⟩
      exact map_at am (fix _ _ _ _ _ ww nw xf rfl wx wa)
    · exact fun a => (full a).trans
        (exists_congr fun w => and_congr_right (mounted m w a))
  · intro h
    refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,h.names,h.key,h.words,?_,h.mounted,?_,?_,?_⟩
    · exact fun x => (h.seed x).trans (or_congr Iff.rfl
        (exists_congr fun i => and_congr_right fun hi => (move i x hi).symm))
    · rintro w n i _ a v ww nw io rfl wi wa iv
      have am := (h.full _).mpr ⟨w,ww,rfl⟩
      rw [← map_at h.mounted wa,← map_at gm iv,← h.mov _ _ _ ww nw io wi]
      exact (am.2 _ nw).2
    · rintro w n x _ a ww nw xf rfl wx wa
      have am := (h.full _).mpr ⟨w,ww,rfl⟩
      rw [← map_at h.mounted wa,← h.fix _ _ _ ww nw xf wx]
      exact (am.2 _ nw).2
    · exact fun a => (h.full a).trans (exists_congr fun w =>
        and_congr_right fun ww => (mounted h.mounted w a ww).symm)

/-- The seed construction supplies both conjuncts. Application is
read only where the corresponding map certificate is available. -/
theorem sharp_actual_em_uniform_word_mount (g γ A Fixed Key Words Z α Y : Nat) :
    sharpEMUniform (fun V s => V.Map (s g) V.omega (s Z) ∧
      SharpEMMount V V.omega (s g) (s γ) (s A) (s Fixed) (s Key) (s Words) (s Z) (s α) (s Y)) := by
  have d : sharpEMUniform (fun V s => ∃ o, o = V.omega ∧ V.Map (s g) o (s Z)) := by
    apply sharpEMUniform.some
    exact (sharpEMUniform.uni_em_ticket_omega_def 0).both (sharpEMUniform.graph (g+1) 0 (Z+1))
  have m : sharpEMUniform (fun V s => V.Map (s g) V.omega (s Z)) :=
    d.congr fun _ _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩
  exact (m.both (sharp_actual_em_uniform_word_mount_graph g γ A Fixed Key Words Z α Y)).congr
    fun _ _ => and_congr_right sharp_actual_em_word_mount_graph_exact

end IU13B2.Dyadic.InternalTree.Loom
