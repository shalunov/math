import IU633Category
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Q K A e L p w : M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def family (M : Model.{u}) (K e L p : M.obj) :=
  img M (keys M K e p) (fun d => M.ordered (side M K e L p d) (tags M K e p d))
def isUnion (M : Model.{u}) (F U : M.obj) :=
  ∀ t, M.mem t U ↔ ∃ R B, M.mem (M.ordered R B) F ∧ M.mem t B
def inside (M : Model.{u}) (Q K A F : M.obj) :=
  ∀ x, M.mem x F → ∃ R B, x = M.ordered R B ∧ (model M).full Q R ∧ M.sub B K ∧
    M.sub (cart M R B) A

namespace Rows
variable (r : Rows M Q K A e L p w)
include r

theorem countKeys (ps : Perfect M) (nc : NoCover M) :
    (model M).count M.omega (keys M K e p) :=
  chan ps nc r.ord r.qset (keyDef M e p) (fun _ ha => (r.pair r.basept ha).1)

theorem inA : inside M Q K A (family M K e L p) := by
  intro x hx
  obtain ⟨d,hd,rfl⟩ := (img_mem _ (sidesDef M K e L p) _).mp hx
  exact ⟨_,_,rfl,(r.rectangle hd).1,fun b hb =>
    ((tags_mem _ _ _ _ _).mp hb).1,(r.rectangle hd).2⟩

theorem subTags : M.sub (allTags M K e p) K := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := (img_mem K (tDef e (V.const p) (V.root _)) t).mp ht
  exact (r.pair r.basept ha).2.1

theorem union : isUnion M (family M K e L p) (allTags M K e p) := by
  intro t
  constructor
  · intro ht
    obtain ⟨a,ha,rfl⟩ := (img_mem K (tDef e (V.const p) (V.root _)) t).mp ht
    have hd := (img_mem K (keyDef M e p) _).mpr ⟨a,ha,rfl⟩
    exact ⟨_,_,(img_mem _ (sidesDef M K e L p) _).mpr ⟨_,hd,rfl⟩,
      (tags_mem _ _ _ _ _).mpr ⟨(r.pair r.basept ha).2.1,a,ha,rfl,rfl⟩⟩
  · rintro ⟨R,B,h,hb⟩
    obtain ⟨d,_,eq⟩ := (img_mem _ (sidesDef M K e L p) _).mp h
    rw [(op_inj (M:=M) eq).2] at hb
    obtain ⟨_,a,ha,_,he⟩ := (tags_mem _ _ _ _ _).mp hb
    exact (img_mem K (tDef e (V.const p) (V.root _)) _).mpr ⟨a,ha,he.symm⟩

end Rows

theorem internal_family (hq : (model M).quotient M.omega M.empty (1 : N M).v Q)
    (hk : (model M).ordinal K) (sq : Square M Q) (ps : Perfect M) (nc : NoCover M)
    (ha : (model M).full (cart M Q K) A) :
    ∃ F U D, (model M).count M.omega F ∧ inside M Q K A F ∧ isUnion M F U ∧
      M.sub U K ∧ (model M).count M.omega D ∧ into M K (cart M D U) := by
  obtain ⟨e,L,p,w,r⟩ := slice hq hk sq ha
  have cd := r.countKeys ps nc
  exact ⟨_,_,_,count_image (sidesDef M K e L p) cd,r.inA,r.union,r.subTags,cd,r.certificate⟩
end IU633FO
