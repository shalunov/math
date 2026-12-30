import IU13BNativeRule5DeriveOrdered

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


open IU13B1.Large.Emb IU13B1.RankClock.Critical

private def UnaryTest (V : ZFCModel.{0}) (U K C B : V.obj) :=
  ∀ o, V.mem o U → (∀ t, V.mem t U → ¬V.mem t o) →
  ∀ a, V.mem a U → V.mem a K →
  ∀ p, V.mem p U → DeriveOrdered V U p o a →
  ∀ z, V.mem z U → IsPair V U p p z → (V.mem z C ↔ V.mem a B)

private theorem unary_test (V : ZFCModel.{0}) :
    Adm V (fun U s => UnaryTest V U (s 0) (s 1) (s 2)) := by
  have endTest := ((derive_pair_adm V 6 5 5 (by decide) (by decide) (by decide)).imp
    ((Emb.member V 6 1).iff (Emb.member V 4 2))).all 6
  have pair := ((derive_ordered_adm V 5 3 4 (by decide) (by decide) (by decide)).imp endTest).all 5
  exact (((Emb.member V 4 3).neg.all 4).imp (((Emb.member V 4 0).imp pair).all 4)).all 3

private def BinaryTest (V : ZFCModel.{0}) (U K C B : V.obj) :=
  ∀ o, V.mem o U → (∀ t, V.mem t U → ¬V.mem t o) →
  ∀ i, V.mem i U → IsPair V U o o i →
  ∀ a, V.mem a U → V.mem a K → ∀ b, V.mem b U → V.mem b K →
  ∀ p, V.mem p U → DeriveOrdered V U p o a →
  ∀ q, V.mem q U → DeriveOrdered V U q i b →
  ∀ z, V.mem z U → IsPair V U p q z →
  ∀ t, V.mem t U → DeriveOrdered V U t a b → (V.mem z C ↔ V.mem t B)

private theorem binary_test (V : ZFCModel.{0}) :
    Adm V (fun U s => BinaryTest V U (s 0) (s 1) (s 2)) := by
  have endTest := ((derive_ordered_adm V 10 5 6 (by decide) (by decide) (by decide)).imp
    ((Emb.member V 9 1).iff (Emb.member V 10 2))).all 10
  have z := ((derive_pair_adm V 9 7 8 (by decide) (by decide) (by decide)).imp endTest).all 9
  have q := ((derive_ordered_adm V 8 4 6 (by decide) (by decide) (by decide)).imp z).all 8
  have p := ((derive_ordered_adm V 7 3 5 (by decide) (by decide) (by decide)).imp q).all 7
  have ab := ((Emb.member V 5 0).imp (((Emb.member V 6 0).imp p).all 6)).all 5
  have one := ((derive_pair_adm V 4 3 3 (by decide) (by decide) (by decide)).imp ab).all 4
  exact (((Emb.member V 4 3).neg.all 4).imp one).all 3

/-- Transfer the read on the literal seed. The support is any
element of j(K) that has its finite tuple in the target. -/
theorem derive_unary_transfer {X Y j K C B a : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (kx : V.mem K X) (cx : V.mem C X) (bx : V.mem B X)
    (read : ∀ x, V.mem x K → (V.mem (unarySeed V x) C ↔ V.mem x B))
    (ak : V.mem a (V.app j K)) (sy : V.mem (unarySeed V a) Y) :
    V.mem (unarySeed V a) (V.app j C) ↔ V.mem a (V.app j B) := by
  have src : UnaryTest V X K C B := by
    intro o ox oe x xx xk p px po z zx zp
    rw [(isPair_iff tx px px zx).mp zp,(derive_ordered_iff tx px ox xx).mp po,
      (derive_empty_iff tx ox).mp oe]
    exact read x xk
  have tgt := (e.transfer3 (unary_test V) kx cx bx).mp src
  have py := ty _ sy (V.ordered V.empty a) (unary_entry V a)
  have ay := ty _ (e.1.2 _ kx).1 _ ak
  have left := ty _ py (V.pair V.empty V.empty) ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have zero := ty _ left V.empty ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact tgt _ zero ((derive_empty_iff ty zero).mpr rfl) _ ay ak _ py
    ((derive_ordered_iff ty py zero ay).mpr rfl) _ sy ((isPair_iff ty py py sy).mpr rfl)

theorem derive_binary_transfer {X Y j K C B a b : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (kx : V.mem K X) (cx : V.mem C X) (bx : V.mem B X)
    (read : ∀ x y, V.mem x K → V.mem y K →
      (V.mem (binarySeed V x y) C ↔ V.mem (V.ordered x y) B))
    (ak : V.mem a (V.app j K)) (bk : V.mem b (V.app j K))
    (sy : V.mem (binarySeed V a b) Y) (aby : V.mem (V.ordered a b) Y) :
    V.mem (binarySeed V a b) (V.app j C) ↔ V.mem (V.ordered a b) (V.app j B) := by
  have src : BinaryTest V X K C B := by
    intro o ox oe i ix ip x xx xk y yx yk p px po q qx qi z zx zp t xt tp
    have io := (isPair_iff tx ox ox ix).mp ip
    rw [(derive_empty_iff tx ox).mp oe,← one_pair] at io
    rw [(isPair_iff tx px qx zx).mp zp,(derive_ordered_iff tx px ox xx).mp po,
      (derive_ordered_iff tx qx ix yx).mp qi,(derive_ordered_iff tx xt xx yx).mp tp,
      (derive_empty_iff tx ox).mp oe,io]
    exact read _ _ xk yk
  have tgt := (e.transfer3 (binary_test V) kx cx bx).mp src
  have py := ty _ sy (V.ordered V.empty a) (binary_entries V a b).1
  have qy := ty _ sy (V.ordered V.one b) (binary_entries V a b).2
  have ay := ty _ (e.1.2 _ kx).1 _ ak
  have by' := ty _ (e.1.2 _ kx).1 _ bk
  have left := ty _ qy (V.pair V.one V.one) ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have one := ty _ left V.one ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have zero := ty _ one _ (at_top V V.empty)
  exact tgt _ zero ((derive_empty_iff ty zero).mpr rfl) _ one
    ((isPair_iff ty zero zero one).mpr (one_pair V)) _ ay ak _ by' bk
    _ py ((derive_ordered_iff ty py zero ay).mpr rfl)
    _ qy ((derive_ordered_iff ty qy one by').mpr rfl)
    _ sy ((isPair_iff ty py qy sy).mpr rfl) _ aby ((derive_ordered_iff ty aby ay by').mpr rfl)

end IU13B1.RankClock.Rule5
