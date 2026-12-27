import Join874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

def Mark (M : Sets.{u}) (x y i j : M.obj) : Prop :=
  ∃ w t, M.mem w (M.app x i) ∧ M.mem t (M.app y j) ∧ red M w t

def Pattern (M : Sets.{u}) (I J U δ x y : M.obj) : Prop :=
  ∀ i, M.mem i I → ∀ j, M.mem j J →
    (Mark M x y i j ↔ M.mem i U ∧ M.app δ i = j)

def Induced (M : Sets.{u}) (H K L F : M.obj) : Prop :=
  ∀ p, M.mem p F ↔ M.Map p L L ∧ ∃ h, M.mem h H ∧
    (∀ j, M.mem j K → M.app h j = j) ∧
    ∀ j, M.mem j L → M.app p j = M.app h j

theorem compare_marks {C I J U K L G H F a b δ g x x' y y' o r r' q : M.obj}
    (hG : action M C I a G) (hH : action M C J b H) (hg : M.mem g G)
    (hU : M.sub U I) (hK : M.sub K J) (hL : M.sub L J) (hδ : M.Map δ U K)
    (hF : Induced M H K L F)
    (hx : ∀ i, M.mem i I → M.app x' i = M.app x (M.app g i))
    (hy : orbit M C J H y o) (hy' : M.mem y' o) (distinct : M.InjOn y J)
    (hr : ∀ j, M.mem j L → M.app r j = M.app y j)
    (hr' : ∀ j, M.mem j L → M.app r' j = M.app y' j)
    (hq : orbit M C L F r' q) (hm : M.mem r q)
    (p : Pattern M I J U δ x y) (p' : Pattern M I J U δ x' y') :
    (∀ i, M.mem i I → (M.mem i U ↔ M.mem (M.app g i) U)) ∧
    ∃ h, M.mem h H ∧ (∀ j, M.mem j L → M.app h j = j) ∧
      ∀ i, M.mem i U → M.app δ (M.app g i) = M.app h (M.app δ i) := by
  obtain ⟨f,hf,hf'⟩ := ((hy _).mp hy').2
  obtain ⟨fm,_,fo,_,fc⟩ := hH.2.2 _ hf
  have gm := (hG.2.2 _ hg).1
  have eq (i j : M.obj) (hi : M.mem i I) (hj : M.mem j J) :
      (M.mem i U ∧ M.app δ i = j) ↔
      (M.mem (M.app g i) U ∧ M.app δ (M.app g i) = M.app f j) := by
    rw [← p' _ hi _ hj,← p _ (gm.2 _ hi).1 _ (fm.2 _ hj).1]
    unfold Mark
    rw [hx _ hi,hf' _ hj]
  have step (i : M.obj) (hi : M.mem i U) :=
    (eq _ _ (hU _ hi) (hK _ (hδ.2 _ hi).1)).mp ⟨hi,rfl⟩
  constructor
  · intro i hi
    refine ⟨fun h => (step _ h).1,fun h => ?_⟩
    obtain ⟨j,hj,e⟩ := fo _ (hK _ (hδ.2 _ h).1)
    exact ((eq i j hi hj).mpr ⟨h,e.symm⟩).1
  · obtain ⟨t,ht,ht'⟩ := ((hq _).mp hm).2
    obtain ⟨tm,d,hd,hk,hl⟩ := (hF t).mp ht
    obtain ⟨h,hh,he⟩ := fc d hd
    have hm' := (hH.2.2 _ hh).1
    refine ⟨h,hh,fun j hj => ?_,fun i hi => ?_⟩
    · have tj := (tm.2 _ hj).1
      apply distinct _ _ (hm'.2 _ (hL _ hj)).1 (hL _ hj)
      rw [he _ (hL _ hj),← hl _ hj,← hf' _ (hL _ tj),← hr' _ tj,← ht' _ hj,hr _ hj]
    · rw [he _ (hK _ (hδ.2 _ hi).1),hk _ (hδ.2 _ hi).1]
      exact (step i hi).2

#print axioms compare_marks
end IU874
