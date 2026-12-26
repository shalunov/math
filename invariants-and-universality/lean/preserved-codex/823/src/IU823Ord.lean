import IU823Tac
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

theorem ltS {a b : N M} : a < S b ↔ a ≤ b := by
  change M.mem a.v (M.sUnion (M.pair b.v (M.pair b.v b.v))) ↔ a = b ∨ M.mem a.v b.v
  simp only [M.union_spec, M.pair_spec]
  constructor
  · rintro ⟨x,e|e,h⟩
    · subst x; exact .inr h
    · subst x; exact .inl (N.ext ((M.pair_spec _ _ _).mp h |>.elim id id))
  · rintro (rfl|h)
    · exact ⟨_,.inr rfl,(M.pair_spec _ _ _).mpr (.inl rfl)⟩
    · exact ⟨_,.inl rfl,h⟩
theorem lt0 (a : N M) : ¬ a < 0 := M.empty_spec _
theorem refl (a : N M) : a ≤ a := Or.inl rfl
theorem next (a : N M) : a < S a := ltS.mpr (refl _)

theorem ir (a : N M) : ¬ a < a := by
  intro h
  obtain ⟨b,hb,e⟩ := M.foundation (M.pair a.v a.v)
    (fun e => M.empty_spec a.v (e ▸ (M.pair_spec _ _ a.v).mpr (.inl rfl)))
  obtain rfl : b = a.v := ((M.pair_spec _ _ _).mp hb).elim id id
  exact e _ h hb

theorem trans {a b c : N M} (h : a < b) (t : b < c) : a < c := by
  have k (n : N M) : ∀ x y : N M, x < y → y < n → x < n := by
    apply D.ind (r:=fun n => ∀ x y : N M, x < y → y < n → x < n) _ _ _ n
    · fo
    · exact fun _ y _ u => (lt0 y u).elim
    intro j ih x y h e
    apply ltS.mpr
    rcases ltS.mp e with rfl|r
    · exact Or.inr h
    · exact Or.inr (ih x y h r)
  exact k c a b h t

theorem casesN (n : N M) : n = 0 ∨ ∃ i, n = S i := by
  apply D.ind (r:=fun n => n = 0 ∨ ∃ i, n = S i) _ (.inl rfl) (fun i _ => .inr ⟨i,rfl⟩) n
  fo


theorem le_of_lt {a b : N M} (h : a < b) : a ≤ b := .inr h
theorem ll {a b c : N M} (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  rcases h with rfl|h
  · exact k
  rcases k with rfl|k
  · exact .inr h
  · exact .inr (trans h k)
theorem llt {a b c : N M} (h : a ≤ b) (k : b < c) : a < c := by
  rcases h with rfl|h
  · exact k
  · exact trans h k
theorem tll {a b c : N M} (h : a < b) (k : b ≤ c) : a < c := by
  rcases k with rfl|k
  · exact h
  · exact trans h k
theorem anti {a b : N M} (h : a ≤ b) (k : b ≤ a) : a = b :=
  h.elim id fun t => (ir _ (tll t k)).elim
theorem Sle {a b : N M} : S a ≤ b ↔ a < b := by
  refine ⟨fun h => tll (next a) h,?_⟩
  suffices ∀ i : N M, a < i → S a ≤ i from this b
  intro i
  apply D.ind (r:=fun j => a < j → S a ≤ j) _ (fun u => (lt0 _ u).elim) _ i
  · fo
  intro j ih h
  rcases ltS.mp h with rfl|h
  · exact refl _
  · exact .inr (ltS.mpr (ih h))

theorem ss {a b : N M} : S a < S b ↔ a < b := ltS.trans Sle
theorem monoS {a b : N M} (h : a ≤ b) : S a ≤ S b := Sle.mpr (ltS.mpr h)
theorem injS {a b : N M} (h : S a = S b) : a = b :=
  anti (ltS.mp (h ▸ next a : a < S b)) (ltS.mp (h.symm ▸ next b : b < S a))
theorem sn (a : N M) : S a ≠ 0 := fun e => lt0 a (e ▸ next a)
theorem zle (a : N M) : 0 ≤ a := by
  apply D.ind (r:=fun x => 0 ≤ x) _ (refl _) _ a
  · fo
  · exact fun i h => .inr (ltS.mpr h)
theorem total (a b : N M) : a ≤ b ∨ b < a := by
  apply D.ind (r:=fun x => ∀ y : N M, x ≤ y ∨ y < x) _ (fun y => .inl (zle y)) _ a b
  · fo
  intro i ih y
  rcases casesN y with rfl|⟨k,rfl⟩
  · exact .inr (ltS.mpr (zle _))
  exact (ih k).elim (fun e => .inl (monoS e)) (fun e => .inr (ss.mpr e))
theorem nlt {a b : N M} (h : b ≤ a) : ¬ a < b := fun e => ir _ (tll e h)
theorem ne_of_lt {a b : N M} (h : a < b) : a ≠ b := fun e => ir _ (e ▸ h)
theorem split_lt (a b : N M) : a < b ∨ b ≤ a := (total b a).symm

theorem pair_test {a b c d : M.obj} (h : M.pair a b = M.pair c d) :
    a = c ∨ a = d := (M.pair_spec _ _ _).mp (h ▸ (M.pair_spec a b a).mpr (.inl rfl))

theorem op_inj {a b c d : M.obj} (h : M.ordered a b = M.ordered c d) : a = c ∧ b = d := by
  unfold Sets.ordered Sets.singleton at h
  have ac : a = c := by
    rcases pair_test (M:=M) h with e|e <;>
      exact ((pair_test (M:=M) e.symm).elim id id).symm
  subst c
  have incl {b d : M.obj} (u : M.pair (M.pair a a) (M.pair a b) =
      M.pair (M.pair a a) (M.pair a d)) : b = a ∨ b = d := by
    have hb := (M.pair_spec _ _ (M.pair a b)).mp (u ▸
      (M.pair_spec (M.pair a a) (M.pair a b) _).mpr (.inr rfl))
    rcases hb with e|e
    · exact .inl (((M.pair_spec _ _ b).mp (e ▸ (M.pair_spec a b b).mpr (.inr rfl))).elim id id)
    · exact (M.pair_spec _ _ b).mp (e ▸ (M.pair_spec a b b).mpr (.inr rfl))
  exact ⟨rfl,(incl h).elim (fun e => (incl h.symm).elim
    (fun k => e.trans k.symm) Eq.symm) id⟩

end IU823FO
