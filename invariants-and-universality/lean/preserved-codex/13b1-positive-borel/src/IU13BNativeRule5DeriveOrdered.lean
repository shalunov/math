import IU13BNativeRule5DerivePull

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


open IU13B1.Large.Emb IU13B1.RankClock.Critical

/-- Scoped Kuratowski pair test. All pair witnesses are found by
transitivity once the pair itself is in the scope. -/
def DeriveOrdered (V : ZFCModel.{0}) (U p a b : V.obj) :=
  ∃ l, V.mem l U ∧ ∃ r, V.mem r U ∧
    IsPair V U a a l ∧ IsPair V U a b r ∧ IsPair V U l r p

theorem derive_ordered_iff {U p a b : V.obj} (tr : V.isTrans U)
    (pu : V.mem p U) (au : V.mem a U) (bu : V.mem b U) :
    DeriveOrdered V U p a b ↔ p = V.ordered a b := by
  constructor
  · rintro ⟨l,lu,r,ru,h,k,t⟩
    rw [(isPair_iff tr lu ru pu).mp t,(isPair_iff tr au au lu).mp h,
      (isPair_iff tr au bu ru).mp k]
    rfl
  · rintro rfl
    have l := tr _ pu (V.pair a a) ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
    have r := tr _ pu (V.pair a b) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact ⟨_,l,_,r,fun _ _ => V.laws.pair_spec _ _ _,fun _ _ => V.laws.pair_spec _ _ _,
      fun _ _ => V.laws.pair_spec _ _ _⟩

theorem derive_ordered_adm (V : ZFCModel.{0}) (p a b : Nat)
    (hp : p < 12) (ha : a < 12) (hb : b < 12) :
    Adm V (fun X t => DeriveOrdered V X (t p) (t a) (t b)) := by
  have l := ((Emb.member V 14 12).iff ((Emb.equal V 14 a).or (Emb.equal V 14 a))).all 14
  have r := ((Emb.member V 14 13).iff ((Emb.equal V 14 a).or (Emb.equal V 14 b))).all 14
  have q := ((Emb.member V 14 p).iff ((Emb.equal V 14 12).or (Emb.equal V 14 13))).all 14
  refine (((l.and (r.and q)).some 13).some 12).congr ?_
  intro X t
  simp (disch := omega) only [DeriveOrdered,IsPair,Function.update_self,Function.update_of_ne]

theorem derive_pair_adm (V : ZFCModel.{0}) (p a b : Nat)
    (hp : p < 12) (ha : a < 12) (hb : b < 12) :
    Adm V (fun X t => IsPair V X (t a) (t b) (t p)) := by
  refine (((Emb.member V 12 p).iff ((Emb.equal V 12 a).or (Emb.equal V 12 b))).all 12).congr ?_
  intro X t
  simp (disch := omega) only [IsPair,Function.update_self,Function.update_of_ne]

theorem derive_empty_iff {U a : V.obj} (tr : V.isTrans U) (au : V.mem a U) :
    (∀ t, V.mem t U → ¬ V.mem t a) ↔ a = V.empty := by
  constructor
  · intro e
    exact V.laws.ext _ _ fun t => ⟨fun ta => (e t (tr _ au _ ta) ta).elim,
      fun te => (V.laws.empty_spec _ te).elim⟩
  · rintro rfl t _
    exact V.laws.empty_spec _

theorem one_pair (V : ZFCModel.{0}) : V.one = V.pair V.empty V.empty := by
  apply V.laws.ext
  intro t
  exact (V.mem_succ _ _).trans ((or_iff_right (V.laws.empty_spec _)).trans
    (or_self_iff.symm.trans (V.laws.pair_spec _ _ _).symm))

end IU13B1.RankClock.Rule5
