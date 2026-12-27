import Marks874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

def AE (M : Sets.{u}) (C I : M.obj) (R : M.obj → Prop) : Prop :=
  ∀ k, M.mem k M.omega → ∃ U, OpenEvent M C I U ∧ Budget M C I U k ∧
    ∀ z, M.Map z I C → ¬ M.mem z U → R z

def Sample (M : Sets.{u}) (C d I a z o : M.obj) : Prop :=
  ∃ x, M.mem x o ∧ ∀ i, M.mem i I → ∃ w,
    join M C d (M.app a i) (M.app z i) w ∧ M.mem w (M.app x i)

def Quotient (M : Sets.{u}) (C I G Q : M.obj) : Prop :=
  ∀ o, M.mem o Q ↔ ∃ x, tuple M C I x ∧ orbit M C I G x o

namespace ZF
variable (z : ZF M) {C I A B b x : M.obj}
include z
theorem constmap (A : M.obj) (hb : M.mem b B) :
    ∃ f, M.Map f A B ∧ ∀ a, M.mem a A → M.app f a = b := by
  obtain ⟨f,hf⟩ := z.prod_exists A (M.singleton b)
  have e {a c : M.obj} (h : M.atPair f a c) : M.mem a A ∧ c = b := by
    obtain ⟨i,j,hi,hj,hp⟩ := (hf _).mp h
    obtain ⟨rfl,rfl⟩ := z.orderedEq hp
    exact ⟨hi,((z.pair_spec _ _ _).mp hj).elim id id⟩
  have g (a : M.obj) (ha : M.mem a A) : M.atPair f a b :=
    (hf _).mpr ⟨a,b,ha,(z.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
  have h (a : M.obj) (ha : M.mem a A) : M.app f a = b :=
    z.application f a b (g a ha) (fun _ q => (e q).2)
  refine ⟨f,⟨?_,?_⟩,h⟩
  · intro t ht
    obtain ⟨a,c,ha,_,rfl⟩ := (hf _).mp ht
    exact ⟨a,ha,by rw [h _ ha,(e ht).2]⟩
  · intro a ha
    rw [h a ha]
    exact ⟨hb,g _ ha⟩

theorem map_empty (B : M.obj) : M.Map M.empty M.empty B :=
  ⟨fun _ h => False.elim (z.empty_spec _ h),fun _ h => False.elim (z.empty_spec _ h)⟩

theorem one_mem : M.mem M.empty M.one := (z.succ_mem _ _).mpr (.inr rfl)

theorem ae_point {R : M.obj → Prop} (h : AE M C I R) : ∃ v, M.Map v I C ∧ R v := by
  apply Classical.byContradiction
  intro bad
  have oneNat : M.mem M.one M.omega := z.infinity.1.2 _ z.infinity.1.1
  obtain ⟨U,_,bound,good⟩ := h _ oneNat
  have all (v : M.obj) (hv : M.Map v I C) : M.mem v U :=
    Classical.byContradiction fun q => bad ⟨v,hv,good v hv q⟩
  obtain ⟨E,F,D,he,hf,hd,g,hg,hinj⟩ := bound _ z.infinity.1.1
  have unique (a b : M.obj) (ha : M.mem a F) (hb : M.mem b F) : a = b := by
    apply z.mapext ((hf _).mp ha) ((hf _).mp hb)
    intro i hi
    apply z.mapext ((he _).mp (((hf _).mp ha).2 _ hi).1)
      ((he _).mp (((hf _).mp hb).2 _ hi).1)
    exact fun _ hx => False.elim (z.empty_spec _ hx)
  obtain ⟨w,hw,_⟩ := z.constmap I ((he _).mpr (z.map_empty _))
  have pair (t : M.obj) (ht : M.Map t M.one M.two) : M.mem (M.ordered w t) D :=
    (hd _).mpr ⟨w,t,(hf w).mpr hw,ht,fun v hv _ => all v hv,rfl⟩
  have zbit : M.mem M.empty M.two := (z.succ_mem _ _).mpr (.inl z.one_mem)
  have obit : M.mem M.one M.two := (z.succ_mem _ _).mpr (.inr rfl)
  obtain ⟨t,ht,et⟩ := z.constmap M.one zbit
  obtain ⟨s,hs,es⟩ := z.constmap M.one obit
  have a := pair t ht
  have b := pair s hs
  have eq := hinj _ _ a b (unique _ _ (hg.2 _ a).1 (hg.2 _ b).1)
  have hts := (z.orderedEq eq).2
  subst s
  exact z.succ_ne M.empty ((es _ z.one_mem).symm.trans (et _ z.one_mem))

omit z in
theorem ae_mono {R S : M.obj → Prop} (h : AE M C I R)
    (i : ∀ v, M.Map v I C → R v → S v) : AE M C I S := by
  intro k hk
  obtain ⟨U,hu,hb,hg⟩ := h k hk
  exact ⟨U,hu,hb,fun v hv n => i v hv (hg v hv n)⟩
end ZF
#print axioms ZF.ae_point
end IU874
