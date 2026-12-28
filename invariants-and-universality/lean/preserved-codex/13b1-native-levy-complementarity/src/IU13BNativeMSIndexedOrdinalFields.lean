import IU13BNativeMSPackedRankValues

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large
variable {M : ZFCModel.{0}}

inductive OrdPackField where
  | space | orderType | rank

def OrdPackField.value (s : OrdPackField) {M : ZFCModel.{0}} (F T L : M.obj) : M.obj :=
  match s with | .space => F | .orderType => T | .rank => L

def OrdPackFieldRead (M : ZFCModel.{0}) (s : OrdPackField) (p v : M.obj) :=
  ∃ F T L q, q = M.ordered T L ∧ p = M.ordered F q ∧ v = s.value F T L

theorem ord_pack_field_unique {s : OrdPackField} {p u v : M.obj}
    (h : OrdPackFieldRead M s p u) (p' : OrdPackFieldRead M s p v) : u = v := by
  obtain ⟨F,T,L,q,rfl,rfl,rfl⟩ := h
  obtain ⟨F',T',L',q',rfl,e,rfl⟩ := p'
  obtain ⟨rfl,t⟩ := ordered_inj (M := M) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
  rfl

theorem actual_ordinal_pack_field {I V H : M.obj} (s : OrdPackField)
    (hm : M.Map H I V)
    (shape : ∀ i, M.mem i I → ∃ F T L q, q = M.ordered T L ∧ M.app H i = M.ordered F q) :
    ∃ W F, M.Map F I W ∧ ∀ i, M.mem i I → OrdPackFieldRead M s (M.app H i) (M.app F i) := by
  have ex i (ii : M.mem i I) : ∃ v, OrdPackFieldRead M s (M.app H i) v := by
    obtain ⟨_,_,_,_,e,p⟩ := shape _ ii
    exact ⟨_,_,_,_,_,e,p,rfl⟩
  obtain ⟨φ,sem⟩ : M.D (fun q => ∃ p, M.atPair (q 2) (q 1) p ∧ OrdPackFieldRead M s p (q 0)) := by
    cases s <;> unfold OrdPackFieldRead OrdPackField.value <;> sets16410
  have form i v : φ.holds M.mem (push v (push i (M.env H))) ↔
      ∃ p, M.atPair H i p ∧ OrdPackFieldRead M s p v := sem _
  obtain ⟨W,w⟩ := M.laws.replacement φ (M.env H) I (by
    intro i ii
    obtain ⟨v,r⟩ := ex _ ii
    refine ⟨v,(form _ _).mpr ⟨_,(hm.2 _ ii).2,r⟩,?_⟩
    intro b bq
    obtain ⟨p,e,read⟩ := (form _ _).mp bq
    exact ord_pack_field_unique ((map_at hm e).symm ▸ read) r)
  obtain ⟨R,r⟩ := M.relate I W (M.env H)
    (fun q => ∃ p, M.atPair (q 2) (q 0) p ∧ OrdPackFieldRead M s p (q 1))
    (by cases s <;> unfold OrdPackFieldRead OrdPackField.value <;> sets16410)
  change M.Rel I W R (fun i v => ∃ p, M.atPair H i p ∧ OrdPackFieldRead M s p v) at r
  obtain ⟨F,fm,fr⟩ := select r (by
    intro i ii
    obtain ⟨v,p⟩ := ex _ ii
    exact ⟨v,(w _).mpr ⟨_,ii,(form _ _).mpr ⟨_,(hm.2 _ ii).2,p⟩⟩,_,(hm.2 _ ii).2,p⟩)
  refine ⟨W,F,fm,fun i ii => ?_⟩
  obtain ⟨p,h,read⟩ := fr _ ii
  exact (map_at hm h).symm ▸ read

end IU13B1.NativeProjection
