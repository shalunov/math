import IU13BNativeMSGlobalWellfounded

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

def WeakRawRosterLocality (M : ZFCModel.{0}) (F d π i q T H : M.obj) :=
  ∀ j a a' X X' A A', M.mem j M.omega →
    PassingWords M F π i q T M.omega M.empty a M.empty M.empty X →
    PassingWords M F π i q T M.omega M.empty a' M.empty M.empty X' →
    NumberCut M X d j A → NumberCut M X' d j A' →
    same M (M.app H j) a a' → A = A'

private def self_inclusion (M : ZFCModel.{0}) : Inclusion M M :=
  ⟨fun x => x,fun _ _ h => h,fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩⟩

private theorem actual_old_order_cut {A R : M.obj} : ∃ B, OrderCut M R A B := by
  obtain ⟨B,h⟩ := M.cut R (M.env A)
    (fun q => ∃ x y, M.mem x (q 1) ∧ M.mem y (q 1) ∧ q 0 = M.ordered x y) (by sets16410)
  change ∀ v, M.mem v B ↔ M.mem v R ∧ ∃ x y, M.mem x A ∧ M.mem y A ∧ v = M.ordered x y at h
  refine ⟨B,fun v => (h v).trans ⟨?_,?_⟩⟩
  · rintro ⟨vr,x,y,ax,ay,e⟩
    have ar : M.mem (M.ordered x y) R := by rw [← e]; exact vr
    exact ⟨x,y,ax,ay,e,ar⟩
  · rintro ⟨x,y,ax,ay,e,r⟩
    have vr : M.mem v R := by rw [e]; exact r
    exact ⟨vr,x,y,ax,ay,e⟩

theorem actual_weak_raw_roster_modulus {F d π i q T : M.obj}
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) :
    ∃ H, M.Map H M.omega M.omega ∧ WeakRawRosterLocality M F d π i q T H := by
  obtain ⟨H,hm,loc⟩ := actual_passing_roster_locality (i := i) word dm di grid
  refine ⟨H,hm,fun j a a' X X' A A' jw p p' ca ca' eq => ?_⟩
  obtain ⟨R,r,_,_,_⟩ := raw_nor_kb_order word p
  obtain ⟨R',r',_,_,_⟩ := raw_nor_kb_order word p'
  obtain ⟨B,b⟩ := actual_old_order_cut (A := A) (R := R)
  obtain ⟨B',b'⟩ := actual_old_order_cut (A := A') (R := R')
  exact (loc M (self_inclusion M) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    jw p p' r r' ca ca' b b' eq (fun _ _ => Iff.rfl)).1

theorem actual_full_path_recovers_weak_label_domains
    {F d π i q T H k l r I S C QMap : M.obj}
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (hm : M.Map H M.omega M.omega) (loc : WeakRawRosterLocality M F d π i q T H)
    (candidates : ∀ z a, real M z → real M a → Inputs M π l r z a →
      M.mem (M.ordered z a) I)
    (raw : ∀ z a, M.mem (M.ordered z a) I → PassingWords M F π i q T
      M.omega M.empty a M.empty M.empty (M.app QMap (M.ordered z a)))
    (nodeDomain : ∀ s j n z a g, M.mem s S → WeakStageKey M s j n z a → M.mem g (M.app C s) →
      M.mem j M.omega ∧ AllEarlierWindows M H j n ∧
      ∃ X A, PassingWords M F π i q T M.omega M.empty a M.empty M.empty X ∧
        NumberCut M X d j A ∧ M.Map g A k) :
    ∀ z a, real M z → real M a → Inputs M π l r z a →
      ∃ S₀ VS d', M.Map S₀ M.omega VS ∧ M.Map d' (M.app QMap (M.ordered z a)) M.omega ∧
      (∀ n, M.mem n M.omega → NumberCut M (M.app QMap (M.ordered z a)) d' n (M.app S₀ n)) ∧
      ∀ s j n z' a' g, M.mem s S → WeakStageKey M s j n z' a' → M.mem g (M.app C s) →
        same M n z z' → same M n a a' → M.Map g (M.app S₀ j) k := by
  intro z a zr ar inp
  let X := M.app QMap (M.ordered z a)
  have r := raw _ _ (candidates _ _ zr ar inp)
  have sub : M.sub X F := fun a ax => ((r _).mp ax).1
  obtain ⟨R,_,_,_,_⟩ := raw_nor_kb_order word r
  obtain ⟨D,dd⟩ := M.relate X M.omega (M.env d) (fun q => M.atPair (q 2) (q 0) (q 1)) (by sets16410)
  change M.Rel X M.omega D (M.atPair d) at dd
  obtain ⟨Dmap,read⟩ := dd.map (by
    intro a ax
    have w := dm.2 _ (sub _ ax)
    exact ⟨_,w.1,w.2,fun _ _ h => (map_at dm h).symm⟩)
  have inj : M.InjOn D X := fun a b aa ba e => di _ _ (sub _ aa) (sub _ ba)
    ((map_at dm (read _ aa)).trans (e.trans (map_at dm (read _ ba)).symm))
  obtain ⟨VS,_,S₀,_,sm,_,cuts,_,_⟩ := exact_number_cut_orders (R := R) Dmap inj
  have cut j (jw : M.mem j M.omega) : NumberCut M X D j (M.app S₀ j) := (cuts _ jw).1
  have oldCut j (jw : M.mem j M.omega) : NumberCut M X d j (M.app S₀ j) := fun b =>
    (cut _ jw b).trans (and_congr_right fun bX => exists_congr fun n =>
      and_congr_right fun nj => dd.2 _ _ bX (M.omega_ord.1 _ jw _ nj))
  refine ⟨S₀,VS,D,sm,Dmap,cut,fun s j n z' a' g ss key gC _ samea => ?_⟩
  obtain ⟨jw,within,XX,A,p,c,ga⟩ := nodeDomain _ _ _ _ _ _ ss key gC
  obtain ⟨m,hm',mn⟩ := within _ (.inr rfl)
  have hsub : M.sub (M.app H j) n := (map_at hm hm').symm ▸ mn
  have eq := loc _ _ _ _ _ _ _ jw p r c (oldCut _ jw)
    (fun k kh => (samea _ (hsub _ kh)).symm)
  exact eq ▸ ga

end IU13B1.NativeProjection
