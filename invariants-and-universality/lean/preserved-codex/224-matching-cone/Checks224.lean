import Votes224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {F P : M.obj} {l k : N M}

def Checks (o : Fn M) (P : N M → Prop) :=
  ∃ g, Computes o g ∧ ∀ i, g i = 0 ↔ P i

variable {A₁ B₁ : N M → Prop}
theorem Checks.congr (a : Checks o A₁) (e : ∀ i, A₁ i ↔ B₁ i) : Checks o B₁ :=
  let ⟨g,c,f⟩ := a; ⟨g,c,fun i => (f i).trans (e i)⟩

theorem Checks.neg (a : Checks o A₁) : Checks o fun i => ¬A₁ i := by
  obtain ⟨g,c,e⟩ := a
  refine ⟨_,c.ifz (Computes.kon 1) (Computes.kon 0),fun i => ?_⟩
  simp only [← e]
  split
  next p => simp [nz,p]
  next p => simp [p]

theorem Checks.and (a : Checks o A₁) (b : Checks o B₁) : Checks o fun i => A₁ i ∧ B₁ i := by
  obtain ⟨g,c,e⟩ := a
  obtain ⟨h,d,f⟩ := b
  refine ⟨_,c.ifz d (Computes.kon 1),fun i => ?_⟩
  simp only [← e,← f]
  split
  next p => simp [p]
  next p => simp [nz,p]

theorem checks_le (a : Computes o g) (b : Computes o h) :
    Checks o (fun i => g i ≤ h i) := ⟨_,a.cut b,fun _ => cut_le _ _⟩

theorem checks_lt (a : Computes o g) (b : Computes o h) :
    Checks o (fun i => g i < h i) := (checks_le a.succ b).congr fun _ => Sle

theorem checks_eq (a : Computes o g) (b : Computes o h) :
    Checks o (fun i => g i = h i) := ((checks_le a b).and (checks_le b a)).congr
  fun _ => ⟨fun e => anti e.1 e.2,fun e => ⟨.inl e,.inl e.symm⟩⟩

def sweep (g : Fn M) (i j z : N M) := if z = 0 then g (cp i j) else z

theorem sweep_iff (a : Inside g) (i n : N M) :
    iter 0 (sweep g i) n = 0 ↔ ∀ j, j < n → g (cp i j) = 0 := by
  have u : Step (sweep g i) := by
    obtain ⟨_,rfl⟩ := a.repr; intro Γ A j k v w; unfold sweep; fw
  apply D.ind (r:=fun n => iter 0 (sweep g i) n = 0 ↔ ∀ j, j < n → g (cp i j) = 0) _ _ _ n
  · obtain ⟨_,rfl⟩ := a.repr; unfold sweep; fw
  · exact ⟨fun _ j h => (lt0 _ h).elim,fun _ => iter_zero _ u⟩
  intro k ih
  rw [iter_succ _ u,sweep]
  constructor
  · intro e
    split at e
    next h =>
      intro j l
      rcases ltS.mp l with rfl|v
      · exact e
      exact ih.mp h _ v
    next h => exact (h e).elim
  intro h
  rw [ite_eq_left (ih.mpr (fun j e => h j (ltS.mpr (.inr e))))]
  exact h k (next _)

theorem checks_all {P : N M → N M → Prop} (a : Computes o h)
    (d : Checks o (fun i => P (lo i) (hi i))) :
    Checks o (fun i => ∀ j, j < h i → P i j) := by
  obtain ⟨g,c,e⟩ := d
  let v := Computes.ident (o:=o)
  refine ⟨_,Computes.loop (s:=sweep g) a (Computes.kon 0)
    (v.right.right.ifz (c.ap (v.left.pair v.right.left)) v.right.right),fun i => ?_⟩
  simp only [sweep_iff c.1,e,lo_cp,hi_cp]

theorem checks_find {P : N M → N M → Prop}
    (d : Checks o (fun i => P (lo i) (hi i))) (h : ∀ i, ∃ j, P i j) :
    ∃ f, Computes o f ∧ ∀ i, P i (f i) := by
  obtain ⟨g,a,e⟩ := d
  have u (i j) : g (cp i j) = 0 ↔ P i j := by simp only [e,lo_cp,hi_cp]
  have w (i) : ∃ j, Smallest (fun t => g (cp i t) = 0) j := by
    apply least
    · obtain ⟨_,rfl⟩ := a.1.repr; fw
    exact (h i).elim fun j z => ⟨_,(u i j).mpr z⟩
  exact ⟨_,a.search (fun i => (w i).choose_spec),fun i => (u i _).mp (w i).choose_spec.1⟩

end Joined224
