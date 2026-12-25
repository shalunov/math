import IUGregoryNativeRawPairAndRunValueStock

universe u

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.DeltaFormula

def bindActualPair {n : ℕ} (p : Fin n)
    (read : (Fin n → Fin (n+4)) → Fin (n+4) → Fin (n+4) → DeltaFormula (n+4)) :
    DeltaFormula n :=
  bExists p (fun a s => bExists s (fun b x =>
    bExists ((b ∘ a) p) (fun c r => bExists r (fun d y =>
      (actualPair ((d ∘ c ∘ b ∘ a) p) ((d ∘ c) x) y).and
        (read (d ∘ c ∘ b ∘ a) ((d ∘ c) x) y)))))

theorem realize_bindActualPair_chained {D : Type u} (R : D → D → Prop)
    {n : ℕ} (p : Fin n)
    (read : (Fin n → Fin (n+4)) → Fin (n+4) → Fin (n+4) → DeltaFormula (n+4))
    (t : Fin n → D) :
    (bindActualPair p read).realize R t ↔
      ∃ s, R s (t p) ∧ ∃ x, R x s ∧ ∃ r, R r (t p) ∧ ∃ y, R y r ∧
      ModelsSetPair R (t p) x y ∧
      (read (fun i => i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+3))).realize R
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t s) x) r) y) := by
  simp only [bindActualPair,realize_bExists,DeltaFormula.realize,realize_actualPair,
    Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  rfl

theorem realize_bindActualPair_of_exactRead {D : Type u} (R : D → D → Prop)
    {n : ℕ} (p : Fin n)
    (read : (Fin n → Fin (n+4)) → Fin (n+4) → Fin (n+4) → DeltaFormula (n+4))
    (t : Fin n → D) (Q : D → D → Prop)
    (hQ : ∀ s x r y,
      (read (fun i => i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+3))).realize R
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t s) x) r) y) ↔ Q x y) :
    (bindActualPair p read).realize R t ↔ ∃ x y, ModelsSetPair R (t p) x y ∧ Q x y := by
  rw [realize_bindActualPair_chained]
  constructor
  · rintro ⟨s,_,x,_,r,_,y,_,hp,h⟩
    exact ⟨x,y,hp,(hQ s x r y).mp h⟩
  · rintro ⟨x,y,hp,h⟩
    obtain ⟨s,r,hs,hr,hp'⟩ := hp
    exact ⟨s,(hp' _).mpr (Or.inl rfl),x,(hs _).mpr rfl,r,(hp' _).mpr (Or.inr rfl),
      y,(hr _).mpr (Or.inr rfl),⟨s,r,hs,hr,hp'⟩,(hQ s x r y).mpr h⟩

end InvariantsUniversality.GregoryFragment.DeltaFormula
