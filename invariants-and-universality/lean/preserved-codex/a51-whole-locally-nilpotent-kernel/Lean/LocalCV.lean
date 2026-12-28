module

public import Walk

/-!
Short return labels reduce to twenty symbols. Only finiteness of the
required return radius matters. We can take one reduction round per
input symbol, using the older proof's mask lemma.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set

variable {X I : Type*} [MeasurableSpace X]
    {A B : Set X} {m n k : ℕ} {E : X → X → Prop}

theorem restrictColor (col : Colorable E B n) (s : A ⊆ B) : Colorable E A n := by
  obtain ⟨c,b,h⟩ := col
  exact ⟨_,b,fun _ x _ y => h _ (s x) _ (s y)⟩

theorem joinColor (ma : MeasurableSet A) (c : Colorable E A m) (d : Colorable E B n) :
    Colorable E (A ∪ B) (m+n) := by
  obtain ⟨f,p,u⟩ := c
  obtain ⟨g,q,v⟩ := d
  have ff := (show Fibers f from p).map (Sum.inl (β := Fin n))
  have gg := (show Fibers g from q).map (Sum.inr (α := Fin m))
  refine ⟨_,(switch ma ff gg).map finSumFinEquiv,?_⟩
  intro x hx y hy a eq
  have e := finSumFinEquiv.injective eq
  by_cases rx : x ∈ A <;> by_cases ry : y ∈ A <;> simp only [rx,ry,ite_true,ite_false,
    reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq] at e
  · exact u _ rx _ ry a e
  exact v _ (hx.resolve_left rx) _ (hy.resolve_left ry) a e

theorem byColors {f : X → Fin n} (hf : Fibers f)
    (piece : ∀ i, Colorable E (A ∩ {x | f x = i}) m) : Colorable E A (n*m) := by
  choose g hg good using piece
  let c (x) := g (f x) x
  have h : Fibers c := by
    intro j
    exact (borel_ex fun i => (hf i).and (hg i j)).congr fun _ => by simp [c]
  refine ⟨_,(hf.pair h).map finProdFinEquiv,?_⟩
  intro x hx y hy a eq
  obtain ⟨u,v⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
  exact good (f x) x ⟨hx,rfl⟩ y ⟨hy,u.symm⟩ a (v.trans (congrArg (fun i => g i y) u.symm))

theorem overlap {f : ℕ → X → Fin (tower n)} (b : ∀ i, Fibers (f i)) :
    ∃ c : X → Fin 16, Fibers c ∧ ∀ x y,
      (∀ i < n, f (i+1) x = f i y) → c x = c y → f 0 x = f 0 y := by
  induction n with
  | zero => exact ⟨f 0,b 0,fun _ _ _ h => h⟩
  | succ n ih =>
    have p : 0 < tower n / 2 := by
      have := tower_min n
      have : 0 < 2^n := pow_pos (by decide) _
      omega
    obtain ⟨t,good⟩ := mask_reduction (show tower (n+1) ≤ 2^(tower n/2) from le_rfl) p 1
    let emb := Fin.castLEEmb (show (tower n/2*2)^1 ≤ tower n by rw [pow_one]; omega)
    let g (i : ℕ) (x : X) := emb (t (f i x) {f (i+1) x})
    have h (i) : Fibers (g i) :=
      ((b i).pair (b (i+1))).map (fun z => emb (t z.1 {z.2}))
    obtain ⟨c,hc,u⟩ := ih h
    refine ⟨c,hc,fun x y r eq => ?_⟩
    have s : ∀ i < n, g (i+1) x = g i y := by
      intro i hi
      unfold g
      rw [r i (by omega),r (i+1) (by omega)]
    exact good _ _ {f 1 x} {f 1 y} (ncard_singleton _).le (ncard_singleton _).le
      (mem_singleton_iff.mpr (r 0 (by omega)).symm) (emb.injective (u x y s eq))

variable {G : Type*} [Group G] [MulAction G X] {D : Alphabet G} {e : ℤ}

/-- A label is constant on all zero-height returns of length at most n. -/
def Agrees (D : Alphabet G) (A : Set X) (n : ℕ) (f : X → I) : Prop :=
  ∀ x ∈ A, ∀ g, Word D n 0 g → g • x ∈ A → f x = f (g • x)

def radiusFor (a : ℕ) := 4*a + 2

variable [Countable G]

theorem readLabels (ha : BorelAction G X) (ma : MeasurableSet A)
    (t : Test D) {f : X → Fin (tower n)} (b : Fibers f)
    (u : Agrees D A (radiusFor n) f) (e : ℤ) :
    ∃ v : ℕ → X → Fin (tower n), (∀ i, Fibers (v i)) ∧ (∀ x ∈ A, v 0 x = f x) ∧
      ∀ x y, Fast D e A n 0 y → Arc D e x y → ∀ i < n, v (i+1) x = v i y := by
  let R := 2*n+1
  have pos : 0 < tower n := lt_of_lt_of_le (by have : 0 < 2^n := pow_pos (by decide) _; omega)
    (tower_min _)
  let _ : Nonempty (Fin (tower n)) := ⟨⟨0,pos⟩⟩
  let P (i : ℕ) (x : X) (j : Fin (tower n)) :=
    ∀ g, Word D R (i*e) g → g • x ∈ A → f (g • x) = j
  have m (i j) : Borel fun x => P i x j := borel_all fun g =>
    (borel_const _).imp (Borel.imp (ha g ma) ((b j).comp (ha g)))
  have ex (i x) : ∃ j, P i x j := by
    by_cases hit : ∃ g, Word D R (i*e) g ∧ g • x ∈ A
    · obtain ⟨h,w,r⟩ := hit
      refine ⟨f (h • x),fun g v s => ?_⟩
      have z := w.mul (v.inv t)
      rw [add_neg_cancel,show R+R = radiusFor n by unfold R radiusFor;omega] at z
      simpa only [mul_smul,inv_smul_smul] using
        u _ s _ z (by rwa [mul_smul,inv_smul_smul])
    exact ⟨f x,fun g v s => (hit ⟨g,v,s⟩).elim⟩
  choose v hv good _ using fun i => chooseCode (m i) (ex i)
  refine ⟨v,hv,?_,?_⟩
  · intro x hx
    have w : Word D R ((0:ℕ)*e) 1 := by
      rw [Nat.cast_zero,zero_mul]
      exact (Word.one D).longer t (by omega)
    simpa only [one_smul] using (good 0 x 1 w (by rwa [one_smul])).symm
  intro x y h a i hi
  obtain ⟨p,_,r⟩ := h.profile t
  obtain ⟨w,s⟩ := r i hi.le
  obtain ⟨g,u,rfl⟩ := a
  have q := w.mul u
  rw [show (i:ℤ)*e+e = ((i+1 : ℕ) : ℤ)*e by rw [Nat.cast_succ,add_mul,one_mul]] at q
  exact (good (i+1) x _ (q.longer t (by unfold R;omega)) (by rwa [mul_smul])).symm.trans
    (by rw [mul_smul]; exact good i _ _ (w.longer t (by unfold R; omega)) s)

theorem reduceColor (ha : BorelAction G X) (ma : MeasurableSet A)
    (t : Test D) (ne : e ≠ 0) {f : X → Fin n} (b : Fibers f)
    (u : Agrees D A (radiusFor n) f) :
    Colorable (fun x y => Arc D e x y ∧ f x ≠ f y) A 20 := by
  have le : n ≤ tower n := by have := tower_min n; have := power_two_bound n; omega
  obtain ⟨v,hv,r⟩ := b.cast le
  have a : Agrees D A (radiusFor n) v :=
    fun x hx g w k => (r _ _).mpr (u x hx g w k)
  obtain ⟨z,hz,init,follow⟩ := readLabels ha ma t hv a e
  obtain ⟨c,hc,sep⟩ := overlap hz
  let H := {x | Fast D e A n 0 x}
  have high : Colorable (fun x y => Arc D e x y ∧ f x ≠ f y) H 16 := by
    refine ⟨c,hc,?_⟩
    intro x hx y hy h eq
    exact h.2 ((r x y).mp (((init _ (Fast.start hx)).symm.trans
      (sep x y (follow _ _ hy h.1) eq)).trans (init _ (Fast.start hy))))
  have low : Colorable (fun x y => Arc D e x y ∧ f x ≠ f y) (Low D e A n) 4 := by
    obtain ⟨g,h,m⟩ := low_color ha ma t ne n
    exact ⟨g,h,fun x hx y hy v => m x hx y hy v.1⟩
  apply restrictColor (joinColor (low_borel ha ma D e n) low high)
  intro x hx
  by_cases h : Fast D e A n 0 x
  · exact .inr h
  exact .inl ⟨hx,h⟩

theorem useLabel (ha : BorelAction G X) (ma : MeasurableSet A)
    (t : Test D) (ne : e ≠ 0) {f : X → Fin n} (b : Fibers f)
    (u : Agrees D A (radiusFor n) f)
    (handle : ∀ B ⊆ A, MeasurableSet B →
      (∀ x ∈ B, ∀ y ∈ B, Arc D e x y → f x = f y) → Colorable (Arc D e) B k) :
    Colorable (Arc D e) A (20*k) := by
  obtain ⟨v,hv,r⟩ := reduceColor ha ma t ne b u
  refine byColors (show Fibers v from hv) (fun i =>
    handle _ inter_subset_left (ma.inter (hv i)) ?_)
  intro x hx y hy arc
  exact by_contra fun d => r x hx.1 y hy.1 ⟨arc,d⟩
    ((show v x = i from hx.2).trans (show v y = i from hy.2).symm)

omit [Countable G] in
theorem revColor (t : Test D) (c : Colorable (Arc D (-e)) A n) :
    Colorable (Arc D e) A n := by
  obtain ⟨f,b,h⟩ := c
  exact ⟨f,b,fun x hx y hy a => (h y hy x hx (a.rev t)).symm⟩

theorem splitFast (ha : BorelAction G X) (ma : MeasurableSet A) (t : Test D)
    (ne : e ≠ 0) (q : ℕ)
    (high : Colorable (Arc D e) {x | Fast D e A q 0 x} k) :
    Colorable (Arc D e) A (4+k) := by
  apply restrictColor (joinColor (low_borel ha ma D e q) (low_color ha ma t ne q) high)
  intro x hx
  by_cases h : Fast D e A q 0 x
  · exact .inr h
  exact .inl ⟨hx,h⟩

end Weiss.Ordered
end
end

@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set

/-- Restrict all subsequent tests, including long jumps, to a single
label fiber. The 20-symbol code pays for the separation of the fibers. -/
theorem useFiber {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    [Countable G] {D : Alphabet G} {e : ℤ} {n k : ℕ} {f : X → Fin n} {A : Set X}
    (ha : BorelAction G X) (ma : MeasurableSet A)
    (t : Test D) (ne : e ≠ 0) (b : Fibers f)
    (u : Agrees D A (radiusFor n) f)
    (piece : ∀ i, Colorable (Arc D e) (A ∩ {x | f x = i}) k) :
    Colorable (Arc D e) A (20*k) := by
  choose g hg good using piece
  have h : Fibers (fun x => g (f x) x) := fun j =>
    (borel_ex fun i => (b i).and (hg i j)).congr fun _ => by simp
  apply useLabel ha ma t ne b u
  refine fun B s _ keep => ⟨_,h,?_⟩
  intro x hx y hy a eq
  have r := keep x hx y hy a
  exact good (f x) x ⟨s hx,rfl⟩ y ⟨s hy,r.symm⟩ a
    (eq.trans (congrArg (fun i => g i y) r.symm))

end Weiss.Ordered
end
end
