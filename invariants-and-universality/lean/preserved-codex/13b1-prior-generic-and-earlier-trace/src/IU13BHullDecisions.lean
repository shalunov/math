import IU13BHullRecode

namespace IU13B1.Hulls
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

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}


def Resolves (V : ZFCModel.{0}) (P L A R B : V.obj) :=
  ∀ x, V.mem x A → ∃ D, V.mem D B ∧ DenseOn V P L D ∧
    ∀ p, V.mem p D → V.atPair R x p ∨ ∀ q, V.mem q P → V.atPair L q p → ¬V.atPair R x q

theorem register (h : OrderOn V P L) (c : Count V A) (R : V.obj) :
    ∃ B, Count V B ∧ Resolves V P L A R B := by
  obtain ⟨_,r⟩ := V.relate A (V.power P) (push P (push L (V.env R)))
    (fun s => ∀ p, V.mem p (s 1) ↔ V.mem p (s 2) ∧ (V.atPair (s 4) (s 0) p ∨
      ∀ q, V.mem q (s 2) → V.atPair (s 3) q p → ¬V.atPair (s 4) (s 0) q)) (by int16410)
  change V.Rel A _ _ (fun x D => ∀ p, V.mem p D ↔ V.mem p P ∧
    (V.atPair R x p ∨ ∀ q, V.mem q P → V.atPair L q p → ¬V.atPair R x q)) at r
  obtain ⟨f,m,k⟩ := select r (by
    intro i _
    obtain ⟨D,d⟩ := V.cut P (push P (push L (push R (V.env i))))
      (fun s => V.atPair (s 3) (s 4) (s 0) ∨ ∀ q,
        V.mem q (s 1) → V.atPair (s 2) q (s 0) → ¬V.atPair (s 3) (s 4) q) (by int16410)
    exact ⟨D,(V.laws.power_spec _ _).mpr (fun _ a => ((d _).mp a).1),d⟩)
  obtain ⟨B,v⟩ := image_graph m
  obtain ⟨_,b,e⟩ := v c
  refine ⟨B,b,?_⟩
  intro x u
  have d := k x u
  refine ⟨_,(e _).mpr ⟨_,u,rfl⟩,⟨fun _ a => ((d _).mp a).1,?_⟩,
    fun _ a => ((d _).mp a).2⟩
  intro p l
  by_cases w : ∃ q, V.mem q P ∧ V.atPair L q p ∧ V.atPair R x q
  · obtain ⟨q,a,b₀,j⟩ := w
    exact ⟨_,(d _).mpr ⟨a,.inl j⟩,b₀⟩
  exact ⟨p,(d _).mpr ⟨l,.inr fun q a e₀ j => w ⟨q,a,e₀,j⟩⟩,h.refl p l⟩

theorem close_relation (V : ZFCModel.{0}) (P L A R : V.obj) :
    ∃ U, V.Rel A P U (fun x p => ∃ q, V.mem q P ∧ V.atPair R x q ∧ V.atPair L p q) := by
  obtain ⟨U,u⟩ := V.relate A P (push P (push R (V.env L)))
    (fun s => ∃ q, V.mem q (s 2) ∧ V.atPair (s 3) (s 0) q ∧ V.atPair (s 4) (s 1) q)
    (by int16410)
  exact ⟨U,u⟩

end IU13B1.Hulls
