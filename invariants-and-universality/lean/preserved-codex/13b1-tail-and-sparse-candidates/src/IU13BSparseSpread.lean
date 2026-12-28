import IU13BSparseDistinct

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}

def Spread (V : ZFCModel.{0}) (P L : V.obj) :=
  ∃ f, V.Map f (C V) P ∧ V.InjOn f (C V) ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) →
      ∀ r, V.mem r P → V.atPair L r (V.app f x) → V.atPair L r (V.app f y) → x = y

theorem Spread.excludes (h : Spread V P L) (tr : V.isTrans T) (c : V.AtMost T V.omega) :
    ¬V.mem P T := by
  obtain ⟨f,m,i,_⟩ := h
  exact fun x => uncountable_reals V (ZFCModel.trans ⟨_,m,i⟩ (ZFCModel.trans (sub_bound (tr _ x)) c))

theorem outside_small (b : V.AtMost B V.omega) : ∃ x, real V x ∧ ¬V.mem x B := by
  by_contra n
  have s : V.sub (C V) B := fun i m => Classical.byContradiction fun h => n ⟨i,m,h⟩
  exact uncountable_reals V (ZFCModel.trans (sub_bound s) b)

theorem spread_from {rel : V.obj → V.obj → Prop} (ord : OrderOn V P L)
    (e : V.Rel (C V) P R rel) (full : ∀ y, V.mem y (C V) → ∃ p, V.mem p P ∧ rel y p)
    (sep : ∀ y z p q r, V.mem y (C V) → V.mem z (C V) → V.mem p P → V.mem q P →
      rel y p → rel z q → V.mem r P → V.atPair L r p → V.atPair L r q → y = z) :
    Spread V P L := by
  obtain ⟨f,m,u⟩ := select e full
  have d (x y) (i : V.mem x (C V)) (j : V.mem y (C V)) (r) :=
    sep x y _ _ r i j (m.2 x i).1 (m.2 y j).1 (u x i) (u y j)
  refine ⟨f,m,?_,d⟩
  intro x y i j k
  have s := (m.2 x i).1
  exact d x y i j _ s (ord.refl _ s) (by rw [← k]; exact ord.refl _ s)

end IU13B1.Sparse
