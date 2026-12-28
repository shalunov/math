import IU13BNativeFiniteNOR

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B2.Dyadic.InternalTree.Rise

variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {A I z B D L K k u s x v : M.obj}

private theorem old_natural {w : E.obj} (n : E.mem w E.omega) :
    ∃ y, M.mem y M.omega ∧ e.j y = w := (e.members _ _).mp (e.natural.symm ▸ n)

theorem partial_read_old_iff (c : Codebook M A I z B D) :
    Read E (e.j I) (e.j s) (e.j x) (e.j v) ↔ Read M I s x v := by
  constructor
  · rintro ⟨i,xi,iv⟩
    obtain ⟨j,_,rfl⟩ := old_natural e (pair_domain (codebook_image e c).idx xi).2
    exact ⟨j,(e.graph _ _ _).mp xi,(e.graph _ _ _).mp iv⟩
  · rintro ⟨j,xi,iv⟩
    exact ⟨e.j j,(e.graph _ _ _).mpr xi,(e.graph _ _ _).mpr iv⟩

private theorem partial_old_output
    (sm : M.Map s k M.omega) {w v : E.obj} (p : Read E (e.j I) (e.j s) w v) :
    ∃ j, e.j j = v := by
  obtain ⟨i,_,sv⟩ := p
  obtain ⟨a,as,eq⟩ := (e.members _ _).mp sv
  obtain ⟨j,_,ae⟩ := sm.1 _ as
  have pair : E.ordered (e.j j) (e.j (M.app s j)) = E.ordered i v := by
    rw [←e.ordered,←ae,eq]
  exact ⟨_,(ordered_inj (M := E) pair).2⟩

private theorem prefix_clear_old_iff (c : Codebook M A I z B D) :
    PrefixClear E (e.j A) (e.j L) (e.j K) (e.j I) (e.j z) (e.j u) (e.j s) (e.j x) ↔
      PrefixClear M A L K I z u s x := by
  unfold PrefixClear
  refine and_congr (not_congr ?_) (not_congr ?_)
  · constructor
    · rintro ⟨j,ju,li⟩
      obtain ⟨n,nu,rfl⟩ := (e.members _ _).mp ju
      exact ⟨n,nu,(e.graph _ _ _).mp li⟩
    · rintro ⟨n,nu,li⟩
      exact ⟨e.j n,(e.mem _ _).mpr nu,(e.graph _ _ _).mpr li⟩
  · constructor
    · rintro ⟨j,jA,li,read⟩
      obtain ⟨y,ya,rfl⟩ := (e.members _ _).mp jA
      exact ⟨y,ya,(e.graph _ _ _).mp li,(partial_read_old_iff e c).mp read⟩
    · rintro ⟨y,ya,li,read⟩
      exact ⟨e.j y,(e.mem _ _).mpr ya,(e.graph _ _ _).mpr li,(partial_read_old_iff e c).mpr read⟩

private theorem prefix_rejects_old_iff (c : Codebook M A I z B D) (sm : M.Map s k M.omega) :
    PrefixRejects E E.omega (e.j A) (e.j L) (e.j K) (e.j I) (e.j z) (e.j B) (e.j D)
      (e.j k) (e.j u) (e.j s) (e.j x) (e.j v) ↔
      PrefixRejects M M.omega A L K I z B D k u s x v := by
  unfold PrefixRejects
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨j,jn,xy,code,bit⟩
      obtain ⟨n,nw,rfl⟩ := old_natural e jn
      exact ⟨n,nw,(e.graph _ _ _).mp xy,(e.graph _ _ _).mp code,
        fun hit => (e.mem _ _).mp (bit ((e.mem _ _).mpr hit))⟩
    · rintro ⟨n,nw,xy,code,bit⟩
      refine ⟨e.j n,?_ ,(e.graph _ _ _).mpr xy,(e.graph _ _ _).mpr code,
        fun hit => (e.mem _ _).mpr (bit ((e.mem _ _).mp hit))⟩
      rw [←e.natural,e.mem]
      exact nw
  · constructor
    · rintro ⟨j,i,jA,xy,ji,code,all⟩
      obtain ⟨y,ya,rfl⟩ := (e.members _ _).mp jA
      obtain ⟨k,_,rfl⟩ := old_natural e (pair_domain (codebook_image e c).idx ji).2
      exact ⟨y,k,ya,(e.graph _ _ _).mp xy,(e.graph _ _ _).mp ji,(e.graph _ _ _).mp code,
        fun a rd => e.inj _ _ (all _ ((partial_read_old_iff e c).mpr rd))⟩
    · rintro ⟨y,k,ya,xy,ji,code,all⟩
      refine ⟨e.j y,e.j k,(e.mem _ _).mpr ya,(e.graph _ _ _).mpr xy,(e.graph _ _ _).mpr ji,
        (e.graph _ _ _).mpr code,?_⟩
      intro a rd
      obtain ⟨j,rfl⟩ := partial_old_output e sm rd
      exact congrArg e.j (all _ ((partial_read_old_iff e c).mp rd))

/-- Exact finite-support truth is unchanged for those partial prefix
codes in the original model. The checked tape need not admit a full
extension on either side. -/
theorem nor_prefix_old_iff (c : Codebook M A I z B D) (sm : M.Map s k M.omega) :
    NORPrefix E E.omega (e.j A) (e.j L) (e.j K) (e.j I) (e.j z) (e.j B) (e.j D)
      (e.j k) (e.j u) (e.j s) ↔ NORPrefix M M.omega A L K I z B D k u s := by
  constructor
  · intro h x xa v read
    obtain ⟨yes,no⟩ := h _ ((e.mem _ _).mpr xa) _ ((partial_read_old_iff e c).mpr read)
    exact ⟨fun eq => (prefix_clear_old_iff e c).mp (yes (congrArg e.j eq)),
      fun ne => (prefix_rejects_old_iff e c sm).mp (no (fun eq => ne (e.inj _ _ eq)))⟩
  · intro h a aA w read
    obtain ⟨x,xa,rfl⟩ := (e.members _ _).mp aA
    obtain ⟨v,rfl⟩ := partial_old_output e sm read
    obtain ⟨yes,no⟩ := h _ xa _ ((partial_read_old_iff e c).mp read)
    exact ⟨fun eq => (prefix_clear_old_iff e c).mpr (yes (e.inj _ _ eq)),
      fun ne => (prefix_rejects_old_iff e c sm).mpr (no (fun eq => ne (congrArg e.j eq)))⟩

theorem signed_prefix_old_iff (c : Codebook M A I z B D) (sm : M.Map s k M.omega)
    (sign : Bool) : SignedPrefix E (e.j I) (e.j z) (e.j x) (e.j s) sign ↔
      SignedPrefix M I z x s sign := by
  constructor
  · intro h v read
    have a := h _ ((partial_read_old_iff e c).mpr read)
    cases sign
    · exact fun eq => a (congrArg e.j eq)
    · exact e.inj _ _ a
  · intro h v read
    obtain ⟨w,rfl⟩ := partial_old_output e sm read
    have a := h _ ((partial_read_old_iff e c).mp read)
    cases sign
    · exact fun eq => a (e.inj _ _ eq)
    · exact congrArg e.j a

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
