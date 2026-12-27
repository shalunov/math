import IU881FlipRoster
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

/-- The recoding graph is used on its exact reducibility arm. The Borel
roster of the numerical index was obtained independently on ActualBorel. -/
def coreRecovery (n : N M) :=
  ∃ C D : Real M, ∃ G H : M.obj, IU821FO.Borel G C ∧ IU821FO.Borel H D ∧
    ∀ z : Real M, M.mem z.v (flipCore d n) →
      ∃ a : Real M, Rel G (joinedName d n z) a ∧
        (∀ j, bit a j = 1 ↔ j = flipIndex d n z) ∧
        Rel H (join (observes d z) a) (otherName d n z) ∧ lo (flipIndex d n z) = 0

theorem flip_recovery (n : N M) : coreRecovery d n := by
  obtain ⟨C,D,G,H,g,h,s,r⟩ := borel_recode_and_recover (0 : N M)
  refine ⟨C,D,G,H,g,h,fun z v => ?_⟩
  obtain ⟨a,l⟩ := g.2.1 (joinedName d n z)
  have e := flip_index_core d n z v
  have f := (s (observes d z) (otherName d n z) a).mp l
  exact ⟨a,l,fun j => (f j).trans ⟨fun b => b.eq e,fun b => b.symm ▸ e⟩,
    (r _ _ _ l (flip_core_reductions d n z v).2).1,e.1.1⟩

theorem flip_index_recovers (n : N M) (z t : Real M)
    (a : M.mem z.v (flipCore d n)) (b : M.mem t.v (flipCore d n))
    (f : observes d z = observes d t) (j : flipIndex d n z = flipIndex d n t) :
    otherName d n z = otherName d n t := by
  have q := flip_index_core d n t b
  unfold leastIndex at q
  rw [← f,← j] at q
  exact (recover_tagged_observation (flip_index_core d n z a) q).2

end IU881.Freeze
