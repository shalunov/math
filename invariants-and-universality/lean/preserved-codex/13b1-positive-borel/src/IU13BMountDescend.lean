import IU13BMountOperations
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

theorem trans_under (e : Elementary M X P j) (tp : M.isTrans P)
    (ax : M.mem A X) (t : M.isTrans A) : M.isTrans (M.app j A) := by
  have q : (∀ i, M.mem i X → M.mem i A → ∀ y, M.mem y X → M.mem y i → M.mem y A) ↔
      ∀ i, M.mem i P → M.mem i (M.app j A) → ∀ y, M.mem y P → M.mem y i → M.mem y (M.app j A) :=
    e.transfer3 (((member M 1 0).imp (((member M 2 1).imp (member M 2 0)).all 2)).all 1) ax ax ax
  intro i ia y yi
  have ip := tp _ (e.1.2 _ ax).1 _ ia
  exact q.mp (fun a _ h b _ => t a h b) _ ip ia y (tp _ ip _ yi) yi

theorem descend_map (e : Elementary M X P j) (tx : M.isTrans X) (tp : M.isTrans P)
    (b : Bounds M X) (ax : M.mem A X) (sx : M.mem s X) (ms : M.Map (M.app j s) (M.app j A) P) :
    M.Map s A X ∧ ∀ i, M.mem i A → M.app j (M.app s i) = M.app (M.app j s) (M.app j i) := by
  obtain ⟨W,wx,sw,tw⟩ := b _ sx
  have z := trans_under e tp wx tw
  have r : M.Map (M.app j s) (M.app j A) (M.app j W) :=
    ⟨ms.1,fun i ia => ⟨edge_mem z ((e.mem_iff sx wx).mpr sw) (ms.2 i ia).2,(ms.2 _ ia).2⟩⟩
  have step : MapInRank M X A W s ↔ MapInRank M P (M.app j A) (M.app j W) (M.app j s) :=
    e.transfer3 (mapInRank_adm M) ax wx sx
  have m := (mapInRank_iff tx ax wx sx).mp (step.mpr
    ((mapInRank_iff tp (e.1.2 _ ax).1 (e.1.2 _ wx).1 (e.1.2 _ sx).1).mpr r))
  have h : M.Map s A X := ⟨m.1,fun _ i => ⟨tx _ wx _ (m.2 _ i).1,(m.2 _ i).2⟩⟩
  exact ⟨h,fun _ i => (map_at ms (elementary_atPair_image e tx tp sx (tx _ ax _ i)
    (h.2 _ i).1 (h.2 _ i).2)).symm⟩
end IU13B1.Neeman
