import IU881GeneratorCore
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable {u v r s : N M}

def tagStep (w u v : N M) :=
  u = v ∨ ∃ r s, r < w ∧ s < w ∧ r ≠ s ∧ v = tagMap w r s u

def prefixCode (l n u : N M) := Cyl (orbitFlip n (unword u)) l

def prefixStep (l u v : N M) :=
  u = v ∨ ∃ n, n < l ∧ v = prefixCode l n u

def route (P : N M → Prop) (R : N M → N M → Prop) : Nat → N M → N M → Prop
  | 0,a,b => a = b
  | n+1,a,b => ∃ c, P c ∧ R a c ∧ route P R n c b

/-- Correct one coordinate at a time, in descending order. The
structural index is the fixed width of the finite generator system. -/
theorem fix_coordinates {P : N M → Prop} {R : N M → N M → Prop}
    (levels : ∀ a, P a → Level w a)
    (repair : ∀ a b, P a → P b → ∀ i, i < w → ∃ c, P c ∧ R a c ∧ look c i = look b i ∧
      ∀ j, j < w → j ≠ i → look c j = look a j)
    (p : P u) (q : P v) (n : Nat) (h : width M n ≤ w)
    (g : ∀ i, width M n ≤ i → i < w → look u i = look v i) : route P R n u v := by
  induction n generalizing u with
  | zero => exact vector_eq (levels u p) (levels v q) (fun i => g i (zle _))
  | succ n ih =>
    have e := Sle.mp h
    obtain ⟨z,r,s,t,y⟩ := repair u v p q _ e
    refine ⟨z,r,s,ih r (.inr e) ?_⟩
    intro i j k
    rcases j with rfl|a
    · exact t
    rw [y i k (Ne.symm (ne_of_lt a)),g i (Sle.mpr a) k]

theorem prefix_read (p : Level l u) (n : N M) {i : N M} (h : i < l) :
    look (prefixCode l n u) i = if i = n then toggleBit (look u i) else look u i := by
  obtain ⟨x,rfl⟩ := p
  have e := agreeCyl (unword_cyl (Cyl x l))
  rw [prefixCode,Cyl,look_tab (bitIn _) h,orbitFlip_bit]
  have t : look (Cyl x l) i = bit (unword (Cyl x l)) i := (look_tab (bitIn x) h).trans (e i h)
  rw [t]
  split
  · rename_i z
    subst i
    rfl
  rfl

theorem flip_mismatch {a b : N M} (p : a = 0 ∨ a = 1) (q : b = 0 ∨ b = 1) (h : a ≠ b) :
    toggleBit a = b ∧ bx a 1 = b := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> simp_all [toggleBit,bx,nz]

theorem prefix_route (p : Level (width M m) u) (q : Level (width M m) v) :
    route (Level (width M m)) (prefixStep (width M m)) m u v := by
  apply fix_coordinates (w:=width M m) (fun _ h => h) _ p q m (refl _)
    (fun _ a b => (ir _ (llt a b)).elim)
  intro a b f g i h
  by_cases e : look a i = look b i
  · exact ⟨a,f,.inl rfl,e,fun _ _ _ => rfl⟩
  refine ⟨prefixCode _ i a,⟨_,rfl⟩,.inr ⟨i,h,rfl⟩,?_,fun j t n => ?_⟩
  · rw [prefix_read f i h,ite_eq_left rfl]
    exact (flip_mismatch (vector_bit f h) (vector_bit g h) e).1
  rw [prefix_read f i t,ite_eq_right n]

theorem pivot_route (p : star (width M m) u) (q : star (width M m) v)
    (y : s < width M m) (f : look u s = 1) (g : look v s = 1) :
    route (star (width M m)) (tagStep (width M m)) m u v := by
  let P := fun a => star (width M m) a ∧ look a s = 1
  have a : route P (tagStep (width M m)) m u v := by
    apply fix_coordinates (w:=width M m) (fun _ h => h.1.1) _ ⟨p,f⟩ ⟨q,g⟩ m (refl _)
      (fun _ a b => (ir _ (llt a b)).elim)
    intro a b x z i h
    by_cases e : look a i = look b i
    · exact ⟨a,x,.inl rfl,e,fun _ _ _ => rfl⟩
    have l : i ≠ s := by rintro rfl; exact e (x.2.trans z.2.symm)
    refine ⟨tagMap _ i s a,⟨tag_star h y l x.1,?_⟩,.inr ⟨i,s,h,y,l,rfl⟩,?_,fun j t n => ?_⟩
    · rw [tag_read _ _ x.1.1 y,linear,ite_eq_right (Ne.symm l),x.2]
    · rw [tag_read _ _ x.1.1 h,linear,ite_eq_left rfl,x.2]
      exact (flip_mismatch (vector_bit x.1.1 h) (vector_bit z.1.1 h) e).2
    rw [tag_read _ _ x.1.1 t,linear,ite_eq_right n]
  have weaken : ∀ n a b, route P (tagStep (width M m)) n a b →
      route (star (width M m)) (tagStep (width M m)) n a b := by
    intro n
    induction n with
    | zero => exact fun _ _ e => e
    | succ _ ih =>
      rintro _ _ ⟨t,h,r,u⟩
      exact ⟨t,h.1,r,ih _ _ u⟩
  exact weaken _ _ _ a

theorem tag_route (p : star (width M m) u) (q : star (width M m) v) :
    route (star (width M m)) (tagStep (width M m)) (m+1) u v := by
  obtain ⟨i,h,g⟩ := q.2
  by_cases e : look u i = 1
  · exact ⟨u,p,.inl rfl,pivot_route p q h e g⟩
  obtain ⟨j,t,y⟩ := p.2
  have l : i ≠ j := by rintro rfl; exact e y
  have a := tag_star h t l p
  refine ⟨_,a,.inr ⟨i,j,h,t,l,rfl⟩,pivot_route a q h ?_ g⟩
  rw [tag_read _ _ p.1 h,linear,ite_eq_left rfl,y,(vector_bit p.1 h).resolve_right e]
  simp [bx]

end IU881.Freeze.Block
