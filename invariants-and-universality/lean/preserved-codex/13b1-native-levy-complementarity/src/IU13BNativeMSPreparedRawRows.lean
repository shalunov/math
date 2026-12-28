import IU13BNativeMSCompatibleCuts
import IU13BNativeMSPreparedKeyMap
import IU13BNativeMSOldStageBank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

/-- The prepared branch uses the very same finite old raw row as its
visible prefix. This produces a real `PassingWords` row, number cut and
order cut on the exact already packed A/B; it never replaces the
ordinal rank of the coded order. -/
theorem native_literal_prepared_raw_row {F d π i q T H j u a A B : M.obj}
    (word : words M F) (loc : WeakRawRosterLocality M F d π i q T H)
    (jw : M.mem j M.omega) (ea : same M (M.app H j) u a)
    (cut : ExactRawCut M F π i q T d M.omega M.one M.empty u j A)
    (ord : ExactRawOrder M M.omega A B) :
    NativeWeakRawRow M F d π i q T j a A B := by
  obtain ⟨X,px⟩ := exists_passingWords M F π i q T M.omega M.empty u M.empty M.empty
  obtain ⟨Y,py⟩ := exists_passingWords M F π i q T M.omega M.empty a M.empty M.empty
  obtain ⟨R,r,_,_,_⟩ := raw_nor_kb_order word py
  have c : NumberCut M X d j A := fun a => (cut a).trans (and_congr (def_ms_passing_exact px) Iff.rfl)
  obtain ⟨D,C⟩ := M.cut Y (push j (M.env d))
    (fun s => ∃ n, M.mem n (s 1) ∧ M.atPair (s 2) (s 0) n) (by sets16410)
  change NumberCut M Y d j D at C
  have eq := loc _ _ _ _ _ _ _ jw px py c C ea
  have cy : NumberCut M Y d j A := eq.symm ▸ C
  refine ⟨Y,R,py,r,cy,fun t => ?_⟩
  refine (ord t).trans ?_
  exact exists_congr fun x => exists_congr fun y => and_congr_right fun xa =>
    and_congr_right fun ya => and_congr_right fun _ => def_kb_iff.trans
      (r.2 _ _ ((cy _).mp xa).1 ((cy _).mp ya).1).symm

/-- Construct the real raw-row binder on every finite visible key by
pulling back the precise old sorted-stage bank. The key uses the
*same* stored modulus H, and A, B and the label packet all come from
one literal old source slot. -/
theorem native_prepared_key_raw_row_bank
    {F d π i q T H κ J K Keys A₀ DA B₀ DB Pack₀ DP : M.obj}
    (word : words M F) (loc : WeakRawRosterLocality M F d π i q T H)
    (hm : M.Map H M.omega M.omega)
    (eligible : ∀ s, M.mem s K → WeakKeyEligible M H s M.omega)
    (bank : M.Product M.omega (M.power M.omega) Keys)
    (a₀ : M.Map A₀ Keys DA) (b₀ : M.Map B₀ Keys DB) (p₀ : M.Map Pack₀ Keys DP)
    (ready : ∀ j u, M.mem j M.omega → real M u →
      ExactRawCut M F π i q T d M.omega M.one M.empty u j (M.app A₀ (M.ordered j u)) ∧
      ExactRawOrder M M.omega (M.app A₀ (M.ordered j u)) (M.app B₀ (M.ordered j u)) ∧
      PackStage M κ M.omega J (M.app A₀ (M.ordered j u)) (M.app B₀ (M.ordered j u))
        (M.app Pack₀ (M.ordered j u))) :
    ∃ Key A B P, M.Map Key K Keys ∧ M.Map A K DA ∧ M.Map B K DB ∧ M.Map P K DP ∧
      (∀ s, M.mem s K → PreparedRawKey M H s (M.app Key s)) ∧
      (∀ s j n z a, M.mem s K → WeakStageKey M s j n z a →
        NativeWeakRawRow M F d π i q T j a (M.app A s) (M.app B s)) ∧
      (∀ s, M.mem s K → PackStage M κ M.omega J (M.app A s) (M.app B s) (M.app P s)) := by
  obtain ⟨Key,km,kr⟩ := actual_prepared_stage_to_raw_key hm eligible bank
  obtain ⟨A,am,ar⟩ := internal_map_compose km a₀
  obtain ⟨B,bm,br⟩ := internal_map_compose km b₀
  obtain ⟨P,pm,pr⟩ := internal_map_compose km p₀
  have slot (s : M.obj) (ss : M.mem s K) :
      ∃ j n z a u, WeakStageKey M s j n z a ∧ M.mem j M.omega ∧ real M u ∧
        same M (M.app H j) u a ∧ M.app Key s = M.ordered j u := by
    obtain ⟨j,n,z,a,m,u,ks,h,p,e⟩ := kr _ ss
    have k := (km.2 _ ss).1
    rw [e] at k
    obtain ⟨j',u',jw,ur,eq⟩ := (bank _).mp k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨_,_,_,_,_,ks,jw,ur,fun b bw =>
      (p b).trans (and_iff_right ((map_at hm h) ▸ bw)),e⟩
  refine ⟨Key,A,B,P,km,am,bm,pm,kr,?_ ,?_⟩
  · intro s j n z a ss k
    obtain ⟨j',n',z',a',u,k',jw,ur,ea,e⟩ := slot _ ss
    obtain ⟨ej,en,ez,ea'⟩ := weak_stage_key_unique k' k
    subst j'
    subst n'
    subst z'
    subst a'
    rw [ar _ ss,br _ ss,e]
    exact native_literal_prepared_raw_row word loc jw ea (ready _ _ jw ur).1 (ready _ _ jw ur).2.1
  · intro s ss
    obtain ⟨j,_,_,_,u,_,jw,ur,_,e⟩ := slot _ ss
    rw [ar _ ss,br _ ss,pr _ ss,e]
    exact (ready _ _ jw ur).2.2

end IU13B1.NativeProjection
