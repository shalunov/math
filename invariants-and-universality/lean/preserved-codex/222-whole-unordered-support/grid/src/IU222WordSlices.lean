import IU222Palette
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

def words (Q : Real M → Prop) (X : Real M → Real M) (o d j : N M) (g : Fn M)
    (m : N M) (r : Real M) := Q r ∧ ∃ i, i < m ∧ Digit X o d j (g i) r

theorem wordsD (q : Region M Q) (x : SignalD M X) (o j : N M) (u : Chart d g) :
    ChoiceDef M (words Q X o d j g) := by
  intro Γ A m r a v
  let i := Num.norm (V.last A)
  exact (q v).and (D.exN ((i.lt a.up).and (digitDef x (Num.const _) (Num.const _) (Num.const _)
    ((FnV.fixed u.1).call i) v.up)))

theorem words_all (Q : Real M → Prop) (X : Real M → Real M) (o j : N M) (u : Chart d g) :
    words Q X o d j g (pow d) = Q := by
  refine funext fun r => propext ⟨And.left,fun v => ?_⟩
  obtain ⟨i,l,h⟩ := (u.2.2 (digitWord o d j (X r))).mp ⟨_,rfl⟩
  exact ⟨v,_,l,h.symm⟩

theorem words_step {F : Charge M} (f : Additive M F) (q : Region M Q) (x : SignalD M X)
    (o j : N M) (u : Chart d g) (l : i < pow d) :
    SameCost (F (words Q X o d j g (S i))) (addCost (F (words Q X o d j g i))
      (F (fun r => Q r ∧ digitTest X (digitQuery o d j (g i)) r))) := by
  simp only [digitTest,digitQuery,lo_cp,hi_cp]
  apply f.split (fun r => wordsD q x o j u (Num.const _) r)
    (fun r => (q r).and (digitDef x (Num.const _) (Num.const _) (Num.const _) (Num.const _) r))
    (fun r => wordsD q x o j u (Num.const _) r)
  · rintro r ⟨_,a,e,h⟩ ⟨_,b⟩
    exact ne_of_lt e (u.2.1 _ _ (IU823FO.trans e l) l (Eq.trans (Eq.symm h) b))
  intro r
  constructor
  · rintro ⟨v,a,e,h⟩
    rcases ltS.mp e with rfl|t
    · exact .inr ⟨v,h⟩
    exact .inl ⟨v,a,t,h⟩
  rintro (⟨v,a,e,h⟩|⟨v,h⟩)
  · exact ⟨v,a,ltS.mpr (.inr e),h⟩
  exact ⟨v,i,next _,h⟩

theorem prefix_compare {F H : N M → Fn M} (f : Tabulated M F) (h : Tabulated M H)
    (v : Under (F 0) (H 0))
    (p : ∀ i, i < m → Under (F i) (H i) → Under (F (S i)) (H (S i))) :
    Under (F m) (H m) := by
  suffices q : m ≤ m → Under (F m) (H m) from q (refl _)
  refine D.ind (r:=fun i => i ≤ m → Under (F i) (H i)) ?_ (fun _ => v) ?_ m
  · let i := Num.norm (V.root M)
    let c := (Num.norm (V.last (base M))).up
    let k := Num.norm (V.last (base M).up)
    exact (i.le (Num.const _)).imp (D.exN (D.allN ((f i.up.up k).le ((h i.up.up k).add c))))
  intro i ih l
  exact p _ (Sle.mp l) (ih (.inr (Sle.mp l)))

theorem words_zero {F : Charge M} (f : Additive M F)
    (Q : Real M → Prop) (X : Real M → Real M) (o d j : N M) (g : Fn M) (k : N M) :
    F (words Q X o d j g 0) k = 0 := by
  have a : words Q X o d j g 0 = fun _ => False := funext fun _ =>
    propext (iff_of_false (fun ⟨_,_,v,_⟩ => lt0 _ v) id)
  rw [a,f.empty]

theorem words_table {F : Charge M} (f : Additive M F) (q : Region M Q) (x : SignalD M X)
    (o j : N M) (u : Chart d g) : Tabulated M (fun i => F (words Q X o d j g i)) :=
  fun i k => f.code (P:=fun _ => words Q X o d j g _ ) k
    (wordsD q x o j u i.up.up.up (RV.view (V.last _)))

end Stopping
end IU222FO.Decode
