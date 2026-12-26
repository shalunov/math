import IU1772Atomic
/-! From arbitrary regular-open names to hereditary ZF names. Ground
membership of the result is a separate question. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open EastonGround EastonBV EastonBV.Name
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Stage
variable (S : Stage P)

def encode : N → ZFSet.{u}
  | .sup I f a => ZFSet.range fun t : {t : I × P // condition t.2 ≤ a t.1} =>
      ZFSet.pair (encode (f t.val.1)) (S.code.tag t.val.2)

theorem hereditary (x : N) : HereditaryName S.forcing (S.encode x) := by
  induction x with
  | sup I f a ih =>
    rw [hereditaryName_iff,encode]
    intro e he
    obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp he
    exact ⟨_,S.iso t.val.2,rfl,ih t.val.1⟩

theorem entry_encode (x : N) (σ : ZFSet.{u}) (p : P) :
    S.Entry (S.encode x) σ p ↔
    ∃ i, condition p ≤ x.weight i ∧ σ = S.encode (x.item i) := by
  cases x with
  | sup I f a =>
    rw [Entry,encode,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨⟨i,t⟩,h⟩,he⟩
      obtain ⟨e,et⟩ := ZFSet.pair_inj.mp he
      have ep : t = p := S.code.inj et
      exact ⟨i,ep ▸ h,e.symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨(i,p),hi⟩,rfl⟩

theorem decode_encode (x : N) : beq (S.decode (S.encode x)) x = ⊤ := by
  induction x with
  | sup I f a ih =>
    let X : N := .sup I f a
    apply eq_top_of_all_roSet
    intro p
    apply (condition_le_iff _ _).mp
    rw [beq_iff,le_inf_iff,S.sub_decode]
    constructor
    · intro σ r he q _ qr
      obtain ⟨i,hi,rfl⟩ := (S.entry_encode X σ r).mp he
      have e : condition q ≤ beq (S.decode (S.encode (X.item i))) (X.item i) :=
        le_top.trans (ih i).ge
      exact le_iSup_of_le i (le_inf ((condition_mono qr).trans hi) e)
    · apply le_iInf
      intro i
      apply le_himp_iff.mpr
      intro q hq
      apply (condition_le_iff _ _).mp
      apply (S.mem_decode _ _ _).mpr
      intro t tq
      have ha : condition t ≤ X.weight i := (condition_mono tq).trans
        (((condition_le_iff _ _).mpr hq).trans inf_le_right)
      refine ⟨t,le_rfl,S.encode (X.item i),t,(S.entry_encode _ _ _).mpr ⟨i,ha,rfl⟩,le_rfl,?_⟩
      exact Internal.flipEq (le_top.trans (ih i).ge)

omit [Preorder P] in
theorem mk_mem (x : ZFSet.{u}) (I : Type u) (f : I → PSet.{u}) :
    x ∈ ZFSet.mk (PSet.mk I f) ↔ ∃ i, x = ZFSet.mk (f i) := by
  obtain ⟨v,rfl⟩ : ∃ v, ZFSet.mk v = x := ⟨_,ZFSet.mk_out x⟩
  rw [ZFSet.mk_mem_iff,PSet.mem_def]
  exact ⟨fun ⟨i,h⟩ => ⟨i,ZFSet.sound h⟩,fun ⟨i,h⟩ => ⟨i,ZFSet.exact h⟩⟩

theorem encode_check (x : PSet.{u}) :
    S.encode (check x) = checkName S.forcing (ZFSet.mk x) := by
  induction x with
  | mk I f ih =>
    apply ZFSet.ext
    intro z
    rw [check,encode,ZFSet.mem_range,mem_checkName]
    constructor
    · rintro ⟨⟨⟨i,p⟩,_⟩,rfl⟩
      refine ⟨ZFSet.mk (f i),(mk_mem _ _ _).mpr ⟨i,rfl⟩,S.code.tag p,S.code.tag_mem p,?_⟩
      exact congrArg (fun a => ZFSet.pair a (S.code.tag p)) (ih i)
    · rintro ⟨y,hy,t,ht,rfl⟩
      obtain ⟨i,rfl⟩ := (mk_mem _ _ _).mp hy
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp ht
      exact ⟨⟨(i,p),le_top⟩,congrArg (fun a => ZFSet.pair a (S.code.tag p)) (ih i)⟩

theorem decode_check (x : PSet.{u}) :
    beq (S.decode (checkName S.forcing (ZFSet.mk x))) (check x) = ⊤ := by
  rw [← S.encode_check,S.decode_encode]

theorem eval_encode {G : Set S.forcing.Conditions} (x : N) (z : ZFSet.{u}) :
    z ∈ val S.forcing G (S.encode x) ↔
      ∃ i, (∃ p, S.iso p ∈ G ∧ condition p ≤ x.weight i) ∧
        z = val S.forcing G (S.encode (x.item i)) := by
  rw [mem_val]
  constructor
  · rintro ⟨σ,p,he,hp,rfl⟩
    obtain ⟨p,rfl⟩ := S.iso.surjective p
    obtain ⟨i,hi,rfl⟩ := (S.entry_encode x σ p).mp he
    exact ⟨i,⟨p,hp,hi⟩,rfl⟩
  · rintro ⟨i,⟨p,hp,hi⟩,rfl⟩
    exact ⟨_,S.iso p,(S.entry_encode x _ p).mpr ⟨i,hi,rfl⟩,hp,rfl⟩
end Stage
end MixedBV.Ground
end
