import FirstJump.Internal.Shifted.Projection
import FirstJump.Internal.Shifted.Random
import FirstJump.Internal.Shifted.Strict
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


theorem present_closed (p : EffectivelyClosed x P) :
    ∃ U, TLe U x ∧ Normal U ∧ ∀ r, P r ↔ ¬OpenAt U 0 r := by
  obtain ⟨V,w,g⟩ := p
  obtain ⟨U,d,a,e⟩ := (uniform_of_le w).normalize
  exact ⟨U,d,a,fun r => (g r).trans (not_congr (e 0 r).symm)⟩

theorem ec_mono (p : EffectivelyClosed x P) (e : TLe x y) : EffectivelyClosed y P := by
  obtain ⟨U,h,g⟩ := p
  exact ⟨U,h.trans e,g⟩

theorem ec_closedCode : EffectivelyClosed x P ↔ ClosedCode x P := by
  refine ⟨fun t => ?_,fun p => p.open_code⟩
  obtain ⟨U,v,q,e⟩ := present_closed t
  refine ⟨fun w => ¬ Mark U 0 w,?_,?_⟩
  · exact (Check.eq (Computes.ap v ((kon 0).pair ident)) (kon 1)).neg.congr
      fun _ => not_congr bit_one
  intro r
  rw [e,covered]
  exact ⟨fun h n a => h ⟨n,(q _ _ _).mpr a⟩,fun h ⟨n,a⟩ => h n ((q _ _ _).mp a)⟩

theorem ec_inter (p : EffectivelyClosed x P) (q : EffectivelyClosed x Q) :
    EffectivelyClosed x (fun z => P z ∧ Q z) := by
  obtain ⟨H,h,e⟩ := ec_closedCode.mp p
  obtain ⟨G,g,v⟩ := ec_closedCode.mp q
  exact ec_closedCode.mpr ⟨_,h.both g,fun r => by dsimp only;rw [e,v];exact
    ⟨fun a i => ⟨a.1 i,a.2 i⟩,fun a => ⟨fun i => (a i).1,fun i => (a i).2⟩⟩⟩

theorem checked_stage {R : N M → Real M} (v : TLe U x) (q : Normal U)
    (p : Accessible (bit x) R) (u : Computes (bit x) a) (h : Computes (bit x) d) :
    Check (bit x) (fun i => stage U (a i) (d i) (R i)) :=
  (Check.eq (Computes.ap v (u.pair (p.cylinder h))) (kon 1)).congr fun _ =>
    bit_one.trans (q _ _ _).symm

theorem check_all (n : Computes (bit x) a) {G : N M → Real M → Prop}
    (l : ∀ i, Local (a i) (G i))
    (q : Check (bit x) (fun w => G (lo w) (sample (hi w)))) :
    Check (bit x) (fun i => ∀ c, G i c) := by
  have h := checkEvery (T:=fun i w => Level (a i) w → G i (sample w))
    (impliesPC (levelPC (n.ap ident.left) ident.right) q) (lastWordPC n).succ
  apply h.congr
  intro i
  constructor
  · intro h c
    exact l i _ _ (fun j u => (agreeCyl (sample_mem (Cyl c (a i))) j u).symm)
      (h _ (ltS.mpr (level_le _ _ ⟨c,rfl⟩)) ⟨c,rfl⟩)
  exact fun h _ _ _ => h _

theorem project_join (p : EffectivelyClosed x P) :
    EffectivelyClosed x (fun r => ∃ t, P (join r t)) := by
  obtain ⟨U,d,q,e⟩ := present_closed p
  let A := fun w => ¬∀ t, stage U 0 (lo w) (join (sample w) t)
  have D : Check (bit x) A := by
    apply Check.neg
    apply check_all (G:=fun w t => stage U 0 (lo w) (join (sample w) t)) ident.left
    · exact fun w _ _ a => stageL _ _ _ _ _ (join_window (fun _ _ => rfl) a)
    exact checked_stage d q ((sampleAccess ident.left).weave (sampleAccess ident.right))
      (kon 0) ident.left.left
  apply ec_closedCode.mpr
  refine ⟨A,D,fun r => ?_⟩
  constructor
  · rintro ⟨t,v⟩ n
    unfold A
    rw [Cyl,lo_tab]
    exact fun a => (e _).mp v (stage_open _ (stageL _ _ _ _ _
      (join_window (fun i l => (agreeCyl (sample_mem (Cyl r n)) i l).symm)
        (fun _ _ => rfl)) (a t)))
  intro v
  apply Classical.byContradiction
  intro h
  let G := fun n t => stage U 0 n (join r t)
  have l : ChoiceDef M G :=
    fun n t => stageD (RV.const _) (Num.const _) n ((RV.const _).join t)
  obtain ⟨n,k⟩ := bounded_stage l
    (fun _ _ _ a => stageL _ _ _ _ _ (join_window (fun _ _ => rfl) a))
    (fun _ _ a _ => stage_mono a _) (fun t => (covered ..).mp
      (not_not.mp fun g => h ⟨t,(e _).mpr g⟩))
  specialize v n
  unfold A at v
  rw [Cyl,lo_tab] at v
  exact v fun t => stageL _ _ _ _ _ (join_window (agreeCyl (sample_mem (Cyl r n)))
      (fun _ _ => rfl)) (k t)

end MartinLR.Recovery
