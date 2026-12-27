import IU631Subset
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}


structure Addresses {M : Model.{u}} (P : N M → Prop) where
  key : N M → N M → N M
  numeric : ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j →
    Num A (fun a => key (i a) (j a))
  bij : ∀ s t i j, P s → P t → key s i = key t j → s = t ∧ i = j
  onto : ∀ n, ∃ s i, P s ∧ key s i = n
  later : ∀ s i, i ≤ key s i
  bounded : ∀ n, ∃ m, ∀ s i, i < n → key s i < m

variable {P : N M → Prop}

def single (a : N M) : Addresses (fun s => s = a) where
  key _ i := i
  numeric _ h := h
  bij _ _ _ _ h g e := ⟨h.trans g.symm,e⟩
  onto n := ⟨a,n,rfl,rfl⟩
  later _ i := refl i
  bounded n := ⟨n,fun _ _ h => h⟩

theorem evInj {a b : N M} (h : ev a = ev b) : a = b :=
  (cp_inj (by simpa only [div_even] using congrArg div2 h :
    cp a 0 = cp b 0)).1

theorem evOdd (a b : N M) : ev a ≠ S (ev b) := by
  intro e
  have h := congrArg div2 e
  rw [div_even,div_odd] at h
  exact nz (cp_inj h).2.symm

def insertFresh (a : N M) (ha : ¬ P a) (k : Addresses P) :
    Addresses (fun s => s = a ∨ P s) where
  key s i := if s = a then ev i else S (ev (k.key s i))
  numeric u v := Num.cond (u.eq (Num.const a)) (v.add v) (((k.numeric u v).add (k.numeric u v)).s)
  bij s t i j hs ht eq := by
    by_cases es : s = a <;> by_cases et : t = a <;> simp only [es,et,ite_true,ite_false] at eq
    · exact ⟨es.trans et.symm,evInj eq⟩
    · exact (evOdd _ _ eq).elim
    · exact (evOdd _ _ eq.symm).elim
    · exact k.bij s t i j (hs.resolve_left es) (ht.resolve_left et) (evInj (injS eq))
  onto n := by
    obtain ⟨i,e|e⟩ := parity n
    · exact ⟨a,i,.inl rfl,by simp only [ite_true,e]⟩
    · obtain ⟨s,j,h,rfl⟩ := k.onto i
      have ne : s ≠ a := fun q => ha (q ▸ h)
      exact ⟨s,j,.inr h,by rw [ite_eq_right ne,e]⟩
  later s i := by
    split
    · exact leP _ _
    · exact ll (k.later _ _) (ll (leP _ _) (le_of_lt (next _)))
  bounded n := by
    obtain ⟨m,h⟩ := k.bounded n
    refine ⟨ev (cp n m),fun s i l => ?_⟩
    split
    · exact llt (le_of_lt (next _)) (evlt (tll l (cpL _ _)))
    · exact evlt (tll (h _ _ l) (cpR _ _))

def addSlot (a : N M) (k : Addresses P) : Addresses (fun s => s = a ∨ P s) := by
  by_cases ha : P a
  · have eq : (fun s => s = a ∨ P s) = P := by
      funext s
      exact propext ⟨fun h => h.elim (fun e => e.symm ▸ ha) id,Or.inr⟩
    rw [eq]
    exact k
  · exact insertFresh a ha k

def layout (p : N M) : Addresses (Used p) :=
  addSlot (fst p) (addSlot (snd p) (single (thd p)))

end IU631FO
