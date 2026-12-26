import GroundClosure

/-! Atomic comparison of a name with a ground object. Both tests are positive
in the recursive relation. Their greatest postfixed point on a transitive
domain exists by first-order separation. No external well-foundedness of
the ground model is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u
namespace IU16410.NameProof
variable (M : ZFCModel.{u})

def bound (A B : M.obj) := M.power (M.power (M.sUnion (M.pair A B)))

def Cell (T s x p : M.obj) := M.atPair T s (M.ordered x p)
def Extends (P p q : M.obj) := M.mem q P ∧ M.sub p q

def LeftRead (T ρ x t : M.obj) := ∃ z, M.mem z x ∧ Cell M T ρ z t
def RightRead (P T σ z t : M.obj) :=
  ∃ ρ r, M.mem r P ∧ M.atPair σ ρ r ∧ M.sub r t ∧ Cell M T ρ z t

def Step (P T σ x p : M.obj) :=
  (∀ ρ r q, M.mem r P → M.atPair σ ρ r → Extends M P p q → M.sub r q →
    ∃ t, Extends M P q t ∧ LeftRead M T ρ x t) ∧
  (∀ z q, M.mem z x → Extends M P p q →
    ∃ t, Extends M P q t ∧ RightRead M P T σ z t)

def Post (D P T : M.obj) := ∀ σ x p, M.mem σ D → M.mem x D → M.mem p P →
  Cell M T σ x p → Step M P T σ x p

def Fixed (D P T : M.obj) := ∀ σ x p, M.mem σ D → M.mem x D → M.mem p P →
  (Cell M T σ x p ↔ Step M P T σ x p)

variable {M}

theorem ordered_bound {A B x y : M.obj} (hx : M.mem x A) (hy : M.mem y B) :
    M.mem (M.ordered x y) (bound M A B) := by
  let U := M.sUnion (M.pair A B)
  have h₁ : M.mem x U := (M.laws.union_spec _ _).mpr
    ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),hx⟩
  have h₂ : M.mem y U := (M.laws.union_spec _ _).mpr
    ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),hy⟩
  apply (M.laws.power_spec _ _).mpr
  intro t ht
  apply (M.laws.power_spec _ _).mpr
  intro z hz
  rcases (M.laws.pair_spec _ _ _).mp ht with rfl | rfl
  · rcases (M.laws.pair_spec _ _ _).mp hz with rfl | rfl <;> exact h₁
  · rcases (M.laws.pair_spec _ _ _).mp hz with rfl | rfl
    · exact h₁
    · exact h₂

theorem child {D σ ρ r : M.obj} (hd : M.isTrans D) (hσ : M.mem σ D)
    (h : M.atPair σ ρ r) : M.mem ρ D := by
  have ht := hd _ hσ _ h
  have hs := hd _ ht (M.singleton ρ) ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact hd _ hs _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))

theorem dCell (i j k l : Nat) : FO M (fun s => Cell M (s i) (s j) (s k) (s l)) := by
  refine fo_equiv (a := fun s => ∃ w, w = M.ordered (s k) (s l) ∧ M.atPair (s i) (s j) w)
    ?_ (fun _ => ⟨by rintro ⟨w,rfl,h⟩; exact h, fun h => ⟨_,rfl,h⟩⟩)
  membership_formula

theorem dExt (i j k : Nat) : FO M (fun s => Extends M (s i) (s j) (s k)) := by
  unfold Extends
  membership_formula

theorem dLeft (i j k l : Nat) : FO M (fun s => LeftRead M (s i) (s j) (s k) (s l)) := by
  unfold LeftRead
  repeat' first | apply dCell | apply dmem | apply dex | apply dand

theorem dRight (i j k l m : Nat) :
    FO M (fun s => RightRead M (s i) (s j) (s k) (s l) (s m)) := by
  unfold RightRead
  repeat' first | apply dCell | apply dent | apply dmem | apply dsub | apply dex | apply dand

theorem dStep (i j k l m : Nat) :
    FO M (fun s => Step M (s i) (s j) (s k) (s l) (s m)) := by
  unfold Step
  repeat' first | apply dLeft | apply dRight | apply dExt | apply dmem | apply dent | apply dsub | apply dand | apply dimp | apply dex | apply dall

theorem dPost (i j k : Nat) : FO M (fun s => Post M (s i) (s j) (s k)) := by
  unfold Post
  repeat' first | apply dCell | apply dStep | apply dmem | apply dimp | apply dall

theorem dGreatest : FO M (fun s => ∃ T, Post M (s 1) (s 2) T ∧ M.mem (s 0) T) := by
  repeat' first | apply dPost | apply dmem | apply dex | apply dand

theorem monotone_step {D P S T σ x p : M.obj} (hd : M.isTrans D)
    (hs : M.mem σ D) (hx : M.mem x D)
    (inc : ∀ ρ z t, M.mem ρ D → M.mem z D → M.mem t P → Cell M S ρ z t → Cell M T ρ z t)
    (h : Step M P S σ x p) : Step M P T σ x p := by
  constructor
  · intro ρ r q hr hp hq hsub
    obtain ⟨t,ht,z,hz,hc⟩ := h.1 ρ r q hr hp hq hsub
    exact ⟨_,ht,_,hz,inc _ _ _ (child hd hs hp) (hd _ hx _ hz) ht.1 hc⟩
  · intro z q hz hq
    obtain ⟨t,ht,ρ,r,hr,hp,hsub,hc⟩ := h.2 _ _ hz hq
    exact ⟨_,ht,_,_,hr,hp,hsub,inc _ _ _ (child hd hs hp) (hd _ hx _ hz) ht.1 hc⟩

theorem fixed_exists {D : M.obj} (hd : M.isTrans D) (P : M.obj) :
    ∃ T, Fixed M D P T := by
  let B := bound M D (bound M D P)
  obtain ⟨T,ht⟩ := separate (dGreatest (M := M)) (push D fun _ => P) B
  have h (w) : M.mem w T ↔ M.mem w B ∧ ∃ S, Post M D P S ∧ M.mem w S := ht w
  have inc (S) (hp : Post M D P S) (ρ z t) (hρ : M.mem ρ D)
      (hz : M.mem z D) (ht' : M.mem t P) (hc : Cell M S ρ z t) :
      Cell M T ρ z t :=
    (h _).mpr ⟨ordered_bound hρ (ordered_bound hz ht'), S,hp,hc⟩
  have post : Post M D P T := by
    intro σ x p hσ hx hP hc
    obtain ⟨S,hS,hc'⟩ := ((h _).mp hc).2
    exact monotone_step hd hσ hx (inc S hS) (hS _ _ _ hσ hx hP hc')
  refine ⟨T, fun σ x p hσ hx hP => ⟨post _ _ _ hσ hx hP, ?_⟩⟩
  intro hs
  let w := M.ordered σ (M.ordered x p)
  let S := M.sUnion (M.pair T (M.singleton w))
  have add (u) : M.mem u S ↔ M.mem u T ∨ u = w := insert_spec (M := M) _ _ _
  have hS : Post M D P S := by
    intro ρ z t hρ hz ht' hc
    refine monotone_step (S := T) hd hρ hz (fun _ _ _ _ _ _ hf => (add _).mpr (.inl hf)) ?_
    rcases (add _).mp hc with old | new
    · exact post _ _ _ hρ hz ht' old
    · obtain ⟨rfl,eq⟩ := ordered_inj (M := M) new
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact hs
  exact inc S hS σ x p hσ hx hP ((add _).mpr (.inr rfl))

end IU16410.NameProof
