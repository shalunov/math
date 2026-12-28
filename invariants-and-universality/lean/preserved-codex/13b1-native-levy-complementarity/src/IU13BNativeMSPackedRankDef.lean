import IU13BNativeMSCountableKeys
import IU13BNativeForcedNonoverlap

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

def WeakKeyActive (M : ZFCModel.{0}) (π l r n s zero one two : M.obj) :=
  ∃ j m z a, WeakStageKey M s j m z a ∧ M.sub m n ∧
    ∀ k b, M.mem k m → M.mem b m →
      (Address M π zero k b → (M.mem k l ↔ M.mem b a)) ∧
      (Address M π one k b → (M.mem k r ↔ M.mem b a)) ∧
      (Address M π two k b → (M.mem k z ↔ M.mem b a))

def WeakActiveIndex (M : ZFCModel.{0}) (π F l r n i zero one two : M.obj) :=
  ∃ s, M.atPair F i s ∧ WeakKeyActive M π l r n s zero one two

def WeakPackedRanks (M : ZFCModel.{0}) (π F O J n l r g zero one two : M.obj) :=
  (∀ i α b, M.mem i n → WeakActiveIndex M π F l r n i zero one two →
    M.atPair O i α → M.atPair g i b → M.mem b α) ∧
  ∀ i j f b c e, M.mem i n → M.mem j n →
    WeakActiveIndex M π F l r n i zero one two → WeakActiveIndex M π F l r n j zero one two →
    e = M.ordered i j → M.atPair J e f → M.atPair g i b → M.atPair g j c →
    ∃ d, M.atPair f b d ∧ M.mem c d

theorem weak_key_active_restrict {π l r n s l' r' n' : M.obj}
    (ln : same M n' l l') (rn : same M n' r r') (sub : M.sub n' n)
    (p : WeakKeyActive M π l' r' n' s M.empty M.one M.two) :
    WeakKeyActive M π l r n s M.empty M.one M.two := by
  obtain ⟨j,m,z,a,key,mn,obs⟩ := p
  have h := (observed_game_inputs_is_prefix_local
    (fun k km => ln _ (mn _ km)) (fun k km => rn _ (mn _ km))
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mpr obs
  exact ⟨j,m,z,a,key,fun k km => sub _ (mn _ km),h⟩

theorem weak_packed_rank_checks_restrict {π F O J n l r g n' l' r' g' : M.obj}
    (ln : same M n' l l') (rn : same M n' r r') (sub : M.sub n' n) (sg : M.sub g' g)
    (h : WeakPackedRanks M π F O J n l r g M.empty M.one M.two) :
    WeakPackedRanks M π F O J n' l' r' g' M.empty M.one M.two := by
  have active i (h : WeakActiveIndex M π F l' r' n' i M.empty M.one M.two) :
      WeakActiveIndex M π F l r n i M.empty M.one M.two := by
    obtain ⟨s,fs,act⟩ := h
    exact ⟨_,fs,weak_key_active_restrict ln rn sub act⟩
  exact ⟨fun i A a ix act oi ga => h.1 _ _ _ (sub _ ix) (active _ act) oi (sg _ ga),
    fun i j f b c e ix jx ia ja r ef gi gj =>
      h.2 _ _ _ _ _ _ (sub _ ix) (sub _ jx) (active _ ia) (active _ ja) r ef (sg _ gi) (sg _ gj)⟩

def WeakPackedCode (M : ZFCModel.{0}) (π F O J θ T : M.obj) :=
  ∀ s, M.mem s T ↔ ∃ n l r g, s = PackNode M n l r M.empty M.empty M.empty g ∧
    M.mem n M.omega ∧ M.sub l n ∧ M.sub r n ∧ M.Map g n θ ∧
    WeakPackedRanks M π F O J n l r g M.empty M.one M.two

end IU13B1.NativeProjection
