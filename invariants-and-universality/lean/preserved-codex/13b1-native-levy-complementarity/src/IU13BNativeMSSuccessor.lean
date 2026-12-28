import IU13BNativeMSNormalize
import RelayGStarAppendNative

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def AppendAt (M : ZFCModel.{0}) (n a b t : M.obj) : Prop :=
  M.sub a t ∧ M.atPair t n b

theorem appendAt_unique {n k a b t t' : M.obj}
    (h : M.Map t (M.succ n) k) (h' : M.Map t' (M.succ n) k)
    (a' : M.Map a n k) (p : AppendAt M n a b t) (p' : AppendAt M n a b t') : t = t' := by
  apply model_word_eq_of_eval h h'
  intro i hi
  rcases (M.mem_succ _ _).mp hi with i' | rfl
  · exact (map_at h (p.1 _ (a'.2 _ i').2)).trans
      ((map_at h' (p'.1 _ (a'.2 _ i').2)).symm)
  · exact (map_at h p.2).trans (map_at h' p'.2).symm

theorem appendAt_exists {n k a b : M.obj} (ha : M.Map a n k) (hb : M.mem b k) :
    ∃ t, M.Map t (M.succ n) k ∧ AppendAt M n a b t := by
  obtain ⟨t,ht,last,pre⟩ := gstar_append ha hb
  refine ⟨t,ht,fun z hz => ?_,last ▸ (ht.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2⟩
  obtain ⟨i,hi,x,_,rfl⟩ := ha.1 _ hz
  have eq := (pre _ hi).trans (map_at ha hz)
  exact eq ▸ (ht.2 _ ((M.mem_succ _ _).mpr (.inl hi))).2

theorem finite_measure_succ_object (M : ZFCModel.{0}) (n k U μ : M.obj) :
    ∃ X ν, (∀ t, M.mem t X ↔ M.Map t (M.succ n) k) ∧
      ∀ D, M.mem D ν ↔ M.sub D X ∧ LargePred M μ (fun a =>
        LargePred M U (fun b => ∃ t, M.mem t D ∧ AppendAt M n a b t)) := by
  obtain ⟨X,hX⟩ := M.map_space (M.succ n) k
  obtain ⟨ν,h⟩ := M.cut (M.power X) (push μ (push U (M.env n)))
    (fun q => ∃ A, M.mem A (q 1) ∧ ∀ a, M.mem a A →
      ∃ B, M.mem B (q 2) ∧ ∀ b, M.mem b B → ∃ t, M.mem t (q 0) ∧
        M.sub a t ∧ M.atPair t (q 3) b) (by sets16410)
  refine ⟨X,ν,hX,fun D => ?_⟩
  rw [h,M.laws.power_spec]
  exact Iff.rfl

theorem finite_measure_succ_cylinder {n k U μ ν X D : M.obj} (hU : Ultra M k U)
    (hX : ∀ t, M.mem t X ↔ M.Map t (M.succ n) k)
    (hν : ∀ D, M.mem D ν ↔ M.sub D X ∧ LargePred M μ (fun a =>
        LargePred M U (fun b => ∃ t, M.mem t D ∧ AppendAt M n a b t)))
    (hμ : ∀ A a, M.mem A μ → M.mem a A → M.Map a n k) {P : M.obj → Prop}
    (hD : ∀ t, M.mem t D ↔ M.mem t X ∧ ∃ a, M.Map a n k ∧ M.sub a t ∧ P a) :
    M.mem D ν ↔ LargePred M μ P := by
  constructor
  · intro d
    obtain ⟨_,A,hA,p⟩ := (hν _).mp d
    refine ⟨A,hA,fun a ha => ?_⟩
    obtain ⟨B,hB,inside⟩ := p _ ha
    obtain ⟨b,hb,_⟩ := hU.free _ hB M.empty
    obtain ⟨t,dt,at'⟩ := inside _ hb
    obtain ⟨tx,a',am,sub,pa⟩ := (hD _).mp dt
    have sa := hμ _ _ hA ha
    have mt := (hX _).mp tx
    have e : a' = a := by
      apply model_word_eq_of_eval am sa
      intro i hi
      exact (map_at mt (sub _ (am.2 _ hi).2)).symm.trans
        (map_at mt (at'.1 _ (sa.2 _ hi).2))
    exact e ▸ pa
  · rintro ⟨A,hA,hAp⟩
    obtain ⟨B,hB⟩ := hU.nonempty
    refine (hν _).mpr ⟨fun t ht => ((hD _).mp ht).1,A,hA,fun a ha => ⟨B,hB,fun b hb => ?_⟩⟩
    have sa := hμ _ _ hA ha
    obtain ⟨t,mt,p⟩ := appendAt_exists sa (hU.sets _ hB _ hb)
    exact ⟨t,(hD _).mpr ⟨(hX _).mpr mt,a,sa,p.1,hAp _ ha⟩,p⟩

end IU13B1.Large
