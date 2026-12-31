import CohenInternal.Rule
import RR.ModelAction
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

open Listing.Path (atTime timeD act actD actS act0)

/-- An element of the model is read as the list of tapes by its ordered
pairs. All prefixes use the model's own iteration of join. -/
def advance (M : Model.{u}) (T : M.obj) (i : N M) (x : Real M) := join x (atTime M T i)

theorem advanceD (M : Model.{u}) (T : M.obj) : FamilyD M (advance M T) :=
  fun i x => x.join (timeD (V.const _) i)

def bank (A : Real M) (T : M.obj) (n i : N M) :=
  act (advance M T) (tab n (fun j => j)) i A

theorem bankD (A : Real M) (T : M.obj) (n : N M) (i : Num C I) :
    RV C (fun v => bank A T n (I v)) :=
  actD (advanceD _ _) (Num.const _) i (RV.const A)

theorem bank_zero (A : Real M) (T : M.obj) (n : N M) : bank A T n 0 = A :=
  act0 (advanceD _ _) _ _

theorem bank_next (A : Real M) (T : M.obj) (l : i < n) :
    bank A T n (S i) = join (bank A T n i) (atTime M T i) := by
  unfold bank
  rw [actS (advanceD M T),look_tab (ident (o:=Null M)).1 l]
  rfl

theorem bank_above (A : Real M) (T : M.obj) (n i : N M) : TLe A (bank A T n i) := by
  apply D.ind (r:=fun i => TLe A (bank A T n i)) _ _ _ i
  · exact D.TLe (RV.const _) (bankD _ _ _ (Num.norm (V.root M)))
  · rw [bank_zero];exact TLe.refl _
  intro j h
  unfold bank
  rw [actS (advanceD M T)]
  exact h.trans (join_l _ _)

/-- Replacement and separation produce the precise degree list, including
the empty prefix. No external choice of representatives is required. -/
theorem bank_set (A : Real M) (T : M.obj) (n : N M) :
    ∃ D : M.obj, StandardForm n D ∧
      ∀ i, i ≤ n → cut D i = degree (bank A T n i) := by
  let f := fun i => M.ordered (N.v i) (degree (bank A T n i))
  have u {Γ : Type u} {C : Ctx M Γ} {I : Γ → N M} (d : Num C I) :
      V C (fun v => f (I v)) := d.v.ord (V.degree (bankD A T n d))
  obtain ⟨D₀,b⟩ := replace M.omega (u (Num.norm (V.root M)))
  obtain ⟨U,h⟩ := sep D₀ (p:=fun z => ∃ i, i ≤ n ∧ z = f i) (by
    apply D.exN
    let j := Num.norm (V.last (base M))
    exact (j.le (Num.const n)).and ((V.root _).up.eq (u j)))
  have v (z) : M.mem z U ↔ ∃ i, i ≤ n ∧ z = f i := by
    rw [h]
    refine ⟨And.right,fun w => ⟨(b z).mpr ?_,w⟩⟩
    obtain ⟨i,_,rfl⟩ := w
    exact ⟨i.v,i.ok,by rw [asN_v]⟩
  have e (i : N M) (l : i ≤ n) : cut U i = degree (bank A T n i) := by
    apply pick_spec (p:=M.atPair U i.v)
    · exact (v _).mpr ⟨i,l,rfl⟩
    intro z k
    obtain ⟨j,_,q⟩ := (v _).mp k
    obtain ⟨a,c⟩ := op_inj q
    obtain rfl := N.ext a
    exact c
  refine ⟨U,fun z => ?_,e⟩
  rw [v]
  apply exists_congr
  intro i
  exact and_congr_right fun l => by rw [e i l]

end CohenWords.Internal
