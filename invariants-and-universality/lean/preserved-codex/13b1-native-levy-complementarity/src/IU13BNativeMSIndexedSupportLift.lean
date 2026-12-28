import IU13BNativeMSLiftPushforward
import IU13BNativeMSLiftSupport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Large
variable {M E : ZFCModel.{0}}

def NativeSupportCover (E : ZFCModel.{0}) (X U D : E.obj) :=
  ∀ B, E.mem B D ↔ E.sub B X ∧ ∃ A, E.mem A U ∧ E.sub A B

def NativeSupportBankRow (E : ZFCModel.{0}) (X U i D : E.obj) :=
  ∃ A B, E.atPair X i A ∧ E.atPair U i B ∧ NativeSupportCover E A B D

/-- One actual receiving model graph of all support lifts, internally
collected over both actual bank maps. No assumption that a subset
read in the receiving lift is already in the ground model. -/
theorem native_model_support_cover_bank {I X U DX DU : E.obj}
    (xm : E.Map X I DX) (um : E.Map U I DU) :
    ∃ W N, E.Map N I W ∧
      ∀ i, E.mem i I → NativeSupportCover E (E.app X i) (E.app U i) (E.app N i) := by
  let W := E.power (E.power (E.sUnion DX))
  obtain ⟨R,r⟩ := E.relate I W (push X (E.env U))
    (fun s => NativeSupportBankRow E (s 2) (s 3) (s 0) (s 1))
    (by unfold NativeSupportBankRow NativeSupportCover; sets16410)
  change E.Rel I W R (NativeSupportBankRow E X U) at r
  obtain ⟨N,nm,n⟩ := select r (by
    intro i ii
    obtain ⟨D,d⟩ := E.cut (E.power (E.app X i)) (E.env (E.app U i))
      (fun s => ∃ A, E.mem A (s 1) ∧ E.sub A (s 0)) (by sets16410)
    have cover : NativeSupportCover E (E.app X i) (E.app U i) D := fun B =>
      (d B).trans (and_congr_left fun _ => E.laws.power_spec _ _)
    have stock : E.mem D W := (E.laws.power_spec _ _).mpr (fun B bd => by
      apply (E.laws.power_spec _ _).mpr
      intro b bB
      exact (E.laws.union_spec _ _).mpr ⟨_,(xm.2 _ ii).1,((cover _).mp bd).1 _ bB⟩)
    exact ⟨D,stock,_,_,(xm.2 _ ii).2,(um.2 _ ii).2,cover⟩)
  refine ⟨W,N,nm,fun i ii => ?_⟩
  obtain ⟨A,B,xa,ub,p⟩ := n _ ii
  exact (map_at xm xa).symm ▸ (map_at um ub).symm ▸ p

theorem native_actual_indexed_support_lifts (e : Inclusion M E)
    {I X U DX DU : M.obj} (xm : M.Map X I DX) (um : M.Map U I DU) :
    ∃ W N, E.Map N (e.j I) W ∧ ∀ i, M.mem i I →
      NativeSupportLift e (M.app X i) (M.app U i) (E.app N (e.j i)) := by
  obtain ⟨W,N,nm,n⟩ := native_model_support_cover_bank (map_image e xm) (map_image e um)
  refine ⟨W,N,nm,fun i ii => ?_⟩
  have h := n _ ((e.mem _ _).mpr ii)
  rw [app_image e xm ii,app_image e um ii] at h
  intro B
  exact (h B).trans (and_congr_right fun _ =>
    ⟨fun ⟨A,am,ab⟩ => by
      obtain ⟨C,c,rfl⟩ := (e.members _ _).mp am
      exact ⟨C,c,ab⟩,
      fun ⟨A,am,ab⟩ => ⟨e.j A,(e.mem _ _).mpr am,ab⟩⟩)

/-- One single bank, with its actual full filter, decision and
κ-completeness readback after the original small forcing. -/
theorem native_actual_small_forcing_support_bank
    {P : Order M.toSets} (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    {κ I X U DX DU : M.obj}
    (o : M.Ordinal κ) (w : M.mem M.omega κ) (small : Small M κ A.carrier)
    (xm : M.Map X I DX) (um : M.Map U I DU)
    (rows : ∀ i, M.mem i I →
      PowerFilter M (M.app X i) (M.app U i) ∧
      PowerDecision M (M.app X i) (M.app U i) ∧
      CompleteOn M κ (M.app U i) ∧ ∀ B, M.mem B (M.app U i) → M.sub B (M.app X i)) :
    let E := extension A g
    let e : Inclusion M E :=
      ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
    ∃ W N, E.Map N (e.j I) W ∧ ∀ i, M.mem i I →
      NativeSupportLift e (M.app X i) (M.app U i) (E.app N (e.j i)) ∧
      PowerFilter E (e.j (M.app X i)) (E.app N (e.j i)) ∧
      PowerDecision E (e.j (M.app X i)) (E.app N (e.j i)) ∧
      CompleteOn E (e.j κ) (E.app N (e.j i)) := by
  let E := extension A g
  let e : Inclusion M E := ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
  obtain ⟨W,N,nm,read⟩ := native_actual_indexed_support_lifts e xm um
  refine ⟨W,N,nm,fun i ii => ⟨read _ ii,?_⟩⟩
  obtain ⟨f,d,c,s⟩ := rows _ ii
  obtain ⟨ν,nf,nd,nc,n⟩ := small_extension_support_measure A g o w small f d c s
  have q : ν = E.app N (e.j i) := E.laws.ext _ _ (fun b => (n b).trans (read _ ii b).symm)
  exact ⟨q ▸ nf,q ▸ nd,q ▸ nc⟩

end IU13B1.Large
