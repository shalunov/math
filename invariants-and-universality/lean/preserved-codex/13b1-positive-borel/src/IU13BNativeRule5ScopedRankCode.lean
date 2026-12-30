import IU13BNativeRule5PackedSat
import IU13BNativeRule5RegisterFrameInacc

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

theorem scopedNextCode (a b : Nat) :
    codesIn (fun V U r => ScopedNext V U (r a) (r b)) :=
  changeCode (ciAll (ciIff (ciMem 0 (b+1)) (ciOr (ciMem 0 (a+1)) (ciEq 0 (a+1)))))
    (fun _ _ _ => Iff.rfl)

theorem native_scoped_levels_code (a H : Nat) :
    codesIn (fun V U r => ScopedLevels V U (r a) (r H)) := by
  unfold ScopedLevels
  refine ciChange (ciSome (ciSome (ciAnd (scopedNextCode (a+2) 1)
    (ciAnd (ciMap (H+2) 1 0)
      (ciBall 1 (ciAll (ciImp (ciEntry (H+4) 1 0)
        (ciAll (ciIff (ciMem 0 1) (ciBex 2 (ciSome
          (ciAnd (ciEntry (H+7) 1 0) (ciSub 2 0))))))))))))) ?_
  intro V U tr r rr
  rfl


theorem native_scoped_rank_inside_code (a e : Nat) :
    codesIn (fun V U r => ScopedRankInside V U (r a) (r e)) := by
  unfold ScopedRankInside
  exact ciChange (ciSome (ciAnd (native_scoped_levels_code (a+1) 0)
    (ciSome (ciAnd (ciEntry 1 (a+2) 0) (ciMem (e+2) 0))))) (fun _ _ _ _ _ => Iff.rfl)


theorem native_scoped_delta_inside_code (d e : Nat) :
    codesIn (fun V U r => ScopedDeltaInside V U (r d) (r e)) :=
  ciBex d (native_scoped_rank_inside_code 0 (e+1))


def ScopedPower (V : ZFCModel.{0})
    (U a b : V.obj) : Prop :=
  (∀ x, V.mem x U → (V.mem x b ↔ V.sub x a))

theorem ScopedPower_code (a b : Nat) :
    codesIn (fun V U r => ScopedPower V U
      (r a) (r b)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (b+1)) (ciSub 0 (a+1))))
    (fun _ _ _ => Iff.rfl)

def ScopedProduct (V : ZFCModel.{0})
    (U X Y P : V.obj) : Prop :=
  (∀ p, V.mem p U → (V.mem p P ↔ (∃ x, V.mem x X ∧ (∃ y, V.mem y Y ∧ p = V.ordered x y))))

theorem ScopedProduct_code (X Y P : Nat) :
    codesIn (fun V U r => ScopedProduct V U
      (r X) (r Y) (r P)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (P+1)) (ciBex (X+1) (ciBex (Y+2) (ciOrdered 2 1 0)))))
    (fun _ _ _ => Iff.rfl)

def ScopedRank (V : ZFCModel.{0})
    (U k B : V.obj) : Prop :=
  (∃ H, V.mem H U ∧ (ScopedLevels V U k H ∧ V.atPair H k B))

theorem ScopedRank_code (k B : Nat) :
    codesIn (fun V U r => ScopedRank V U
      (r k) (r B)) := by
  exact changeCode
     (ciSome (ciAnd (native_scoped_levels_code (k+1) 0) (ciEntry 0 (k+1) (B+1))))
    (fun _ _ _ => Iff.rfl)

def ScopedShortProjection (V : ZFCModel.{0})
    (U K P c x C B : V.obj) : Prop :=
  (∃ f, V.mem f U ∧ (∃ a, V.mem a U ∧ (∃ p, V.mem p P ∧ (p = V.ordered f a ∧ ((∀ b, V.mem b K → V.atPair f
  b x) ∧ (∃ y, V.mem y U ∧ (V.atPair c p y ∧ (V.sub B C ∧ (∀ q, V.mem q C → (V.mem q B ↔ V.mem q
  y))))))))))

theorem ScopedShortProjection_code (K P c x C B : Nat) :
    codesIn (fun V U r => ScopedShortProjection V U
      (r K) (r P) (r c) (r x) (r C) (r B)) := by
  exact changeCode
     (ciSome (ciSome (ciBex (P+2) (ciAnd (ciOrdered 0 2 1) (ciAnd (ciBall (K+3) (ciEntry 3 0 (x+4)))
     (ciSome (ciAnd (ciEntry (c+4) 1 0) (ciAnd (ciSub (B+4) (C+4)) (ciBall (C+4) (ciIff (ciMem 0 (B+5))
     (ciMem 0 1)))))))))))
    (fun _ _ _ => Iff.rfl)

end IU13B1.RankClock.Rule5.Scope
