import IU631Top
import IU631Bound
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


namespace Palette
variable (p : Palette Z)

theorem finiteHit (I : Iso M Z) (hom : Hom Z) (hn : 3 ≤ n)
    {A : Set (Point L)} (ha : Full (XO Z) A) (y : Point L) :
    ∃ x : Fin n → Point L, Function.Injective x ∧ (∀ i, x i ∈ A) ∧ p.Win x y := by
  obtain ⟨t,S,s,hS⟩ := omegaSlice I hom ha
  let k := n-3
  obtain ⟨w,T,iw,sw,st,b,dis⟩ := pads I hom s k
  obtain ⟨R,u,r,m,cap⟩ := p.bound hom w b
  obtain ⟨v,iv,rv,ev⟩ := p.hits R r (y,m)
  let e : Fin n ≃ Fin 3 ⊕ Fin k := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]
    unfold k
    omega)
  let d := Sum.elim v w
  let x (j) := (d (e j),t)
  have dif (a i) : v a ≠ w i := fun eq => dis i (eq ▸ u (rv a))
  have id' : Function.Injective d := by
    rintro (a|a) (c|c) eq
    · exact congrArg _ (iv eq)
    · exact (dif a c eq).elim
    · exact (dif c a eq.symm).elim
    · exact congrArg _ (iw eq)
  refine ⟨x,fun _ _ h => e.injective (id' (Prod.mk.inj h).1),?_,?_⟩
  · intro j
    apply hS
    rcases e j with a|a
    · exact st (u (rv a))
    · exact sw a
  · let f := fun j => e.symm (.inl j)
    have q : p.query x f = (y,m) := by
      refine Eq.trans (congrArg p.paint ?_) ev
      funext i
      change d (e (e.symm (.inl i))) = v i
      rw [e.apply_symm_apply]
      rfl
    refine ⟨f,by rw [q],?_⟩
    intro j h
    rw [q] at h
    let z := fun i => (x (j i)).1
    have hz (i) : (∃ l, z i = w l) ∨ ∃ a, z i = v a := by
      change (∃ l, d (e (j i)) = w l) ∨ ∃ a, d (e (j i)) = v a
      rcases e (j i) with a|a
      · exact .inr ⟨a,rfl⟩
      · exact .inl ⟨a,rfl⟩
    exact congrArg Prod.fst ((p.onlyTop w cap iv rv z hz h).trans ev)

end Palette

theorem countablePositive (I : Iso M Z) (ad : IU823FO.AD M) (hn : 3 ≤ n)
    {J : U} (hj : Ternary Z J) : Positive Z (omegaMem Z) n := by
  obtain ⟨p⟩ := palette hj
  exact p.realize n (fun _ s => p.finiteHit I (pairLaw I ad) hn s)

end IU631Final
