import IU632TraceP

/-! Equality patterns of two shifted tails on the model's own omega. -/
namespace IU823FO.TraceP
universe u
variable {M : Model.{u}} {p q r : Fn M}

def F (p q : Fn M) := ∃ r s, ∀ i j,
  p (plus r i) = p (plus r j) ↔ q (plus s i) = q (plus s j)

def Admissible (p : Fn M) :=
  (∀ i, p i = 0 ∨ p i = 1 ∨ p i = S 1) ∧ ∀ i, p i ≠ p (S i)

theorem admissibleP {x y z : Real M} (h : Apart x y z) : Admissible (P x y z) :=
  ⟨rangeP h,adjacent h⟩

theorem F.refl (p : Fn M) : F p p := ⟨0,0,fun _ _ => Iff.rfl⟩

theorem F.symm (h : F p q) : F q p := by
  obtain ⟨a,b,u⟩ := h
  exact ⟨b,a,fun i j => (u i j).symm⟩

theorem plusAssoc (a b c : N M) : plus (plus a b) c = plus a (plus b c) := by
  apply D.ind (r:=fun i => plus (plus a b) i = plus a (plus b i)) _ _ _ c
  · fd
  · rw [p0,p0]
  · intro i h; rw [ps,h,ps,ps]

/-- Align the two middle tails at the sum of their offsets. -/
theorem F.trans (h : F p q) (k : F q r) : F p r := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨plus a c,plus d b,fun i j => ?_⟩
  have l := h (plus c i) (plus c j)
  have u := k (plus b i) (plus b j)
  rw [← plusAssoc b c i,← plusAssoc b c j,comm b c,plusAssoc,plusAssoc c] at l
  rw [plusAssoc,plusAssoc a,plusAssoc d,plusAssoc d]
  exact l.trans u

theorem F.of_tail (h : Tail p q) : F p q := by
  obtain ⟨a,b,u⟩ := h
  exact ⟨a,b,fun i j => by rw [u i,u j]⟩

theorem definableF {Γ : Type u} {A : Ctx M Γ} {f g : Γ → Fn M}
    (hf : FnV A f) (hg : FnV A g) : D A (fun t => F (f t) (g t)) := by
  obtain ⟨_,_,rfl⟩ := hf.repr
  obtain ⟨_,_,rfl⟩ := hg.repr
  unfold F; fd

theorem definableAdmissible {Γ : Type u} {A : Ctx M Γ} {f : Γ → Fn M}
    (hf : FnV A f) : D A (fun t => Admissible (f t)) := by
  obtain ⟨_,_,rfl⟩ := hf.repr
  unfold Admissible; fd

end IU823FO.TraceP
