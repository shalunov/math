import IU222InternalCharge
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {F H : Charge M} {J : Real M → N M} {P : Real M → Prop} {n : N M}

theorem charge_partition (f : Additive M F) (h : Additive M H) (p : Region M P)
    (j : IndexD M J) (b : ∀ r, P r → J r ≤ n)
    (v : ∀ i, i ≤ n → Under (F (fun r => P r ∧ J r = i)) (H (fun r => P r ∧ J r = i))) :
    Under (F P) (H P) := by
  let T := fun i r => P r ∧ J r < i
  have d : ChoiceDef M T := fun i r => (p r).and ((j r).lt i)
  have g (m) : m ≤ S n → Under (F (T m)) (H (T m)) := by
    apply D.ind (r:=fun i => i ≤ S n → Under (F (T i)) (H (T i))) _ _ _ m
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp (charge_compareD f h (P:=fun t => T (asN M t))
        (d i.up.up.up.up.up (RV.view (V.last _))))
    · intro _
      have e : T 0 = fun _ => False :=
        funext fun _ => propext (iff_of_false (fun a => lt0 _ a.2) id)
      rw [e]; exact exact_under (fun k => .inl ((f.empty k).trans (h.empty k).symm))
    intro i ih u
    let B := fun r => P r ∧ J r = i
    have l : Region M (T i) := fun r => d (Num.const _) r
    have q : Region M B := fun r => (p r).and ((j r).eq (Num.const _))
    have a : Region M (T (S i)) := fun r => d (Num.const _) r
    have e (r) (c : T i r) (g : B r) : False := ne_of_lt c.2 g.2
    have z (r) : T (S i) r ↔ T i r ∨ B r := by
      constructor
      · intro y
        rcases ltS.mp y.2 with w|w
        · exact .inr ⟨y.1,w⟩
        exact .inl ⟨y.1,w⟩
      rintro (w|w)
      · exact ⟨w.1,ltS.mpr (.inr w.2)⟩
      exact ⟨w.1,ltS.mpr (.inl w.2)⟩
    have w : i ≤ n := ltS.mp (Sle.mp u)
    exact (f.split l q a e z).1.trans
      (((ih (ll (.inr (next _)) u)).add (v i w)).trans (h.split l q a e z).2)
  have e : T (S n) = P := funext fun r =>
    propext ⟨And.left,fun a => ⟨a,ltS.mpr (b r a)⟩⟩
  rw [← e]
  exact g _ (refl _)


end IU222FO.Decode
