import NTNDensity

/-! Read the center pieces consecutively, or the left and right margins
consecutively, in their actual order. The same indexing reads the whole
word in a nonbirth. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Sizes
open Symbolic Feldman Window Slide

variable (S : Sizes) (h : (2*S.K)^2 = S.B) {p t : ℕ}
abbrev lengthAt (t : ℕ) := S.J*(2*(S.L*t))
def series (t : ℕ) (u : Fin 2) (z : S.Row) (i : Fin (S.lengthAt t)) :=
  S.band (t := t) u z.1 (if u = 0 then S.edgeTag h z else S.core h z)
    i.divNat i.modNat.divNat i.modNat.modNat

theorem series_at (u : Fin 2) (z : S.Row) (j : Fin S.J) (b : Fin 2) (i : S.time t) :
    S.series h t u z (finProdFinEquiv (j,finProdFinEquiv (b,i))) =
      S.band u z.1 (if u = 0 then S.edgeTag h z else S.core h z) j b i := by
  let F := S.band (t := t) u z.1 (if u = 0 then S.edgeTag h z else S.core h z)
  exact (apply_pair (fun a x => F a x.divNat x.modNat) j
    (finProdFinEquiv (b,i))).trans (apply_pair (F j) b i)

theorem full_series (p : ℕ) (z : S.Row) (i : S.pos p) :
    S.common h p false z i =
      S.series h (p^2) 0 z (i.cast (congrArg (S.J * ·) (S.equalWidth p).symm)) := rfl

theorem center_series (z : S.Row) (j : Fin S.J) (b : Fin 2) (i : S.time (p^2-p)) :
    S.common h p true z (place j (.inr (.inl (b,i)))) =
      S.series h (p^2-p) 1 z (finProdFinEquiv (j,finProdFinEquiv (b,i))) := by
  rw [series_at]
  exact S.weave_at _ _ _ _ _

theorem margin_series (z : S.Row) (j : Fin S.J) (b : Fin 2) (i : S.time p) :
    S.common h p true z (place j (if b = 0 then .inl i else .inr (.inr i))) =
      S.series h p 0 z (finProdFinEquiv (j,finProdFinEquiv (b,i))) := by
  rw [series_at]
  fin_cases b
  · exact S.weave_at _ _ _ _ _
  · exact S.weave_at _ _ _ _ _

def datum (t : ℕ) (u : Fin 2) (z : S.Row) (x : ℕ) :=
  if hx : x < S.lengthAt t then (S.series h t u z ⟨x,hx⟩).2.val else 0

def slot (j : Fin S.J) (b : Fin 2) (k : Fin (4*S.X)) (x : Fin (S.Y*t)) :
    Fin (S.lengthAt t) :=
  finProdFinEquiv (j,finProdFinEquiv (b,(S.splitTime t).symm (k,x)))

theorem slot_val (j : Fin S.J) (b : Fin 2) (k : Fin (4*S.X)) (x : Fin (S.Y*t)) :
    (S.slot j b k x).val = S.Y*t*(4*S.X*(2*j.val+b.val)+k.val)+x.val := by
  simp only [slot,finProdFinEquiv_apply_val,splitTime,symm_trans_apply,finCongr_symm,
    finCongr_apply,Fin.val_cast,symm_symm,L]
  ring

theorem series_grid (ht : 0 < t) (u : Fin 2) (z : S.Row) (i : Fin (S.lengthAt t)) :
    ∃ j b k, At S.old t
      (S.fineRank u z.1 (if u = 0 then S.edgeTag h z else S.core h z) j b k)
      (S.datum h t u z) (S.Y*t*(i.val/(S.Y*t))) := by
  obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b,w⟩,rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨⟨k,x⟩,rfl⟩ := (S.splitTime t).symm.surjective w
  have hp := Nat.mul_pos S.Ypos ht
  refine ⟨j,b,k,?_⟩
  intro l hl
  let y : Fin (S.Y*t) := ⟨l,hl⟩
  have he : (S.slot j b k x).val / (S.Y*t) = 4*S.X*(2*j.val+b.val)+k.val := by
    rw [slot_val,add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt x.isLt,zero_add]
  have hy : S.Y*t*((S.slot j b k x).val/(S.Y*t))+l = (S.slot j b k y).val := by
    rw [he,slot_val]
  change S.datum h t u z (S.Y*t*((S.slot j b k x).val/(S.Y*t))+l) = _
  rw [hy,datum,dite_eq_left (S.slot j b k y).isLt,Fin.eta,slot,series_at,band,lower]
  simp only [Equiv.apply_symm_apply]
  exact formula _ y

def Thin {k : ℕ} (f g : Fin k → S.Letter) :=
  ∀ (x y : ℕ → Fin k) (m : ℕ), (∀ i < m, x i < x (i+1)) → (∀ i < m, y i < y (i+1)) →
    (∀ i ≤ m, f (x i) = g (y i)) → S.old*(m+1) ≤ 5*k

theorem series_thin (ht : 0 < t) (u : Fin 2) (z w : S.Row)
    (hne : u = 0 ∧ z ≠ w ∨ u = 1 ∧ S.q z ≠ S.q w) :
    S.Thin (S.series h t u z) (S.series h t u w) := by
  intro x y m hx hy he
  have hs : 8 ≤ S.old := by unfold old;have := S.many;omega
  have hl : span S.old S.N t ≤ S.lengthAt t := by
    have hu : S.Y ≤ S.L := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) S.Xpos)
    exact le_trans (Nat.mul_le_mul_right t hu)
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_left _ S.Jpos))
  apply density (f := S.datum h t u z) (g := S.datum h t u w) hs ht hl _
    (fun i => (x i).val) (fun i => (y i).val) m hx hy (x m).isLt (y m).isLt
  · intro i hi
    simp only [datum,dite_eq_left (x i).isLt,dite_eq_left (y i).isLt,Fin.eta,he i hi]
  · intro i hi l hl
    obtain ⟨j,b,k,hf⟩ := S.series_grid h ht u z ⟨i,hi⟩
    obtain ⟨j',b',k',hg⟩ := S.series_grid h ht u w ⟨l,hl⟩
    refine ⟨_,_,?_,hf,hg⟩
    intro hq
    obtain ⟨_,⟨hz,hy⟩,_⟩ := S.fine_fresh hq
    rcases hne with ⟨rfl,hne⟩|⟨rfl,hne⟩
    · exact hne (Prod.ext hz ((S.tag h).injective hy))
    · exact hne (Prod.ext hz (Prod.mk.inj ((S.tag h).injective hy)).1)

end ToralAbC.Nested.Sizes
