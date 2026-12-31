import CohenInternal.RowBudget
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

def OnlyC (W : Real M) (n : N M) := ∀ i, i < n → bit W i ≠ 1

theorem OnlyC.localizes (h : OnlyC W n) (ad : AD M) : Localizes W n := by
  suffices ∀ j, j ≤ n → Localizes W j from this _ (refl _)
  intro k
  apply D.ind (r:=fun i => i ≤ n → Localizes W i) _ _ _ k
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (localizesD W i)
  · exact fun _ => local_zero _
  intro i ih l
  have t := Sle.mp l
  exact local_step_at ad (fun b => (h _ t b).elim) (ih (.inr t))

def FitsBox (u n : N M) (T : M.obj) :=
  ∀ i, i < n → InCyl (atTime M T i) (look u i)

theorem fitsBoxD (u : N M) (n : Num C I) (t : V C F) :
    D C (fun z => FitsBox u (I z) (F z)) := by
  apply D.allN
  let i := Num.norm (V.last C)
  exact (i.lt n.up).imp (inCylD (Listing.Path.timeD t.up i) ((Num.const _).look i))

theorem FitsBox.push (b : FitsBox w i T) (x : InCyl X (look w i)) :
    FitsBox w (S i) (CohenWords.Internal.push T i X) := by
  intro j l
  rw [push_spec]
  rcases ltS.mp l with rfl|v
  · rw [ite_eq_left rfl];exact x
  rw [ite_eq_right (ne_of_lt v)]
  exact b _ v

theorem Typical.witness (v : Typical w P₁) : ∃ x, InCyl x w ∧ P₁ x := by
  obtain ⟨D₀,b,t⟩ := v
  obtain ⟨x,y,h⟩ := dense_meets b w
  exact ⟨x,y,t x h y⟩

theorem High.witness (v : High W n w E) : ∃ T, FitsBox w n T ∧ E T := by
  obtain ⟨K,b,y,o⟩ := v
  have p (k) : k ≤ n → ∃ T, FitsBox w k T ∧ M.mem T (cut K k) := by
    apply D.ind (r:=fun i => i ≤ n → ∃ T, FitsBox w i T ∧ M.mem T (cut K i)) _ _ _ k
    · let i := Num.norm (V.root M)
      apply D.imp (i.le (Num.const _));apply D.ex
      let t := V.last (base M)
      exact (fitsBoxD w i.up t).and (t.mem (cutD (V.const _) i.up))
    · exact fun _ => ⟨_,fun i t => (lt0 _ t).elim,b⟩
    intro i ih l
    have h := Sle.mp l
    obtain ⟨T,g,c⟩ := ih (.inr h)
    have u := y _ h _ c
    by_cases a : bit W i = 1
    · have r := (u.1 a).many
      obtain ⟨x,z,f⟩ := (cylinder_majority _).meets (Q₁:=fun x =>
        InCyl x (look w i) ∧ M.mem (push T i x) (cut K (S i)))
        (Thin.sub r (by
          rintro s ⟨b,d⟩
          exact ⟨b,fun t => d ⟨b,t⟩⟩))
      exact ⟨_,g.push f.1,f.2⟩
    obtain ⟨x,z,f⟩ := (u.2 a).witness
    exact ⟨_,g.push z,f⟩
  obtain ⟨T,t,z⟩ := p n (refl _)
  exact ⟨_,t,o _ z⟩

end CohenWords.Internal
