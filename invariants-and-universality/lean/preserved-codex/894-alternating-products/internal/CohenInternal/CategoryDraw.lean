import CohenInternal.Persistence
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

theorem good_category (g : ∀ X : Real M, ∃ B : Real M, Dense B ∧
      ∀ G, AllOpen B G → OneGeneric X G)
    (u : Full W i (Good A W n i)) (a : bit W i ≠ 1) (l : i < n)
    (c : CatFull A W i) : Full W (S i) (Good A W n (S i)) := by
  apply Full.extend _ (goodD A W n (Num.const _) (V.root M))
  apply (u.both c).mono
  rintro T ⟨t,D₀,d,h⟩
  refine ⟨fun e => (a e).elim,fun _ => ?_⟩
  obtain ⟨B,b,v⟩ := g (bank A T i i)
  obtain ⟨U,y,p⟩ := combine_dense b d
  refine ⟨U,y,fun r z j w => ?_⟩
  rcases ltS.mp w with rfl|s
  · unfold Clause
    rw [bank_push _ _ _ (refl _) (.inr l),bank_trim _ _ (.inr l),push_spec,ite_eq_left rfl]
    exact ⟨fun e => (a e).elim,fun _ => ⟨v _ (p _ z).1,h _ (p _ z).2⟩⟩
  exact good_push r t (.inr l) s

def Tail (A : Real M) (n i : N M) (T : M.obj) :=
  ∀ j, i = S j → ∀ k,
    Thin (fun r => ¬Mixed A (bank A T n j) (atTime M T j) r) k

theorem tailD (A : Real M) (n i : N M) (t : V C F) :
    D C (fun x => Tail A n i (F x)) := by
  apply D.allN
  let j := Num.norm (V.last C)
  apply D.imp ((Num.const i).eq j.s)
  apply D.allN
  apply D.exR
  let k := (Num.norm (V.last C.up)).up
  let u := RV.view (V.last C.up.up)
  apply D.and (boundD u k)
  apply allR
  let r := RV.view (V.last C.up.up.up)
  let b := banksD A n t.up j
  let g := Listing.Path.timeD t.up j
  exact (mixedD (RV.const A) b.up.up.up g.up.up.up r).neg.imp (openD u.up k.up r)

theorem full_tail (a : Alternates W n) (b : bit W i = 1) (l : i < n)
    (z : ∀ j, i = S j → MixFull A W j) : Full W i (Tail A n i) := by
  rcases casesN i with rfl|⟨j,rfl⟩
  · exact (full_zero _ _).mpr fun j e => (sn j e.symm).elim
  apply Full.extend _ (tailD A n _ (V.root M))
  apply (z j rfl).mono
  rintro T ⟨D₀,d,h⟩
  refine ⟨fun g => (((a j l).mp g) b).elim,fun _ => ⟨D₀,d,?_⟩⟩
  intro G g k e
  obtain rfl := injS e
  have t := IU823FO.trans (next _) l
  rw [bank_push _ _ _ (refl _) (.inr t),bank_trim _ _ (.inr t),push_spec,ite_eq_left rfl]
  exact h _ g

end CohenWords.Internal
