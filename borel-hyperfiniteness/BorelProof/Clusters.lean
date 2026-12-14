module

public import BorelProof.Stabilizers

/-!
# Anchor clusters, packing, visible radii and the orbit exhaustion
-/

/-! ## Horiz -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

variable [MeasurableSpace X]
variable {Q : Type*} [Group Q] {P R : Set Q} {c : Chart K Y Q}

structure Good (T : Set G) (q : ℕ) (Z : Set X) : Prop where
  meas : MeasurableSet Z
  cuts : ∃ W : Fin q → Set X, ∃ d : ℕ, (∀ i, MeasurableSet (W i) ∧ Small T (W i) d) ∧
    remaining univ W ⊆ Z

theorem Good.full (T : Set G) : Good T 0 (univ : Set X) :=
  ⟨MeasurableSet.univ,Fin.elim0,0,fun i => Fin.elim0 i,subset_univ _⟩

theorem Good.inter (u : Good T m A) (v : Good T n B) : Good T (m+n) (A ∩ B) := by
  obtain ⟨W,d,hw,sw⟩ := u.cuts
  obtain ⟨V,e,hv,sv⟩ := v.cuts
  let C := Sum.elim W V
  refine ⟨u.meas.inter v.meas,fun i => C (finSumFinEquiv.symm i),max d e,?_,?_⟩
  · intro i
    change MeasurableSet (C (finSumFinEquiv.symm i)) ∧ Small T (C (finSumFinEquiv.symm i)) (max d e)
    cases t : (finSumFinEquiv.symm i : Fin m ⊕ Fin n) with
    | inl j => exact ⟨(hw j).1,(hw j).2.weaken (le_max_left _ _)⟩
    | inr j => exact ⟨(hv j).1,(hv j).2.weaken (le_max_right _ _)⟩
  intro x hx
  have a (i : Fin m ⊕ Fin n) : x ∉ C i := by
    simpa only [Equiv.symm_apply_apply] using
      (remaining_iff.mp hx).2 (finSumFinEquiv i)
  exact ⟨sw (remaining_iff.mpr ⟨mem_univ _,fun i => a (.inl i)⟩),
         sv (remaining_iff.mpr ⟨mem_univ _,fun i => a (.inr i)⟩)⟩

theorem Good.of_cuts {W : Fin q → Set X}
    (h : ∀ i, MeasurableSet (W i) ∧ Small T (W i) D) :
    Good T q (remaining univ W) :=
  ⟨MeasurableSet.univ.diff (MeasurableSet.iUnion fun i => (h i).1),W,D,h,Subset.rfl⟩

def SepProj (c : Chart K Y Q) (A : Set X) (S : Set G) (P : Set Q) (f : X → Fin n) :=
  ∀ x ∈ Y ∩ A, ∀ y ∈ Y ∩ A, Step S x y → f x = f y → Proj c P x y → Proj c 1 x y

variable [Countable G] [StandardBorelSpace X]

theorem Chart.palette [K.Normal] [Group.IsNilpotent K] (c : Chart K Y Q)
    (ha : BorelAction G X) (hp : P.Finite) :
    ∃ n : ℕ, ∀ S, BoundedBy K S → ∃ q : ℕ,
      ∀ E : Set G, E.Finite → E ⊆ S → ∀ T : Set G, Test T →
        ∃ A : Set X, Good T q A ∧ ∃ f : X → Fin n, Fibers f ∧ SepProj c A E P f := by
  induction P, hp using Set.Finite.induction_on with
  | empty =>
    refine ⟨1,fun S _ => ⟨0,fun E _ _ T _ => ⟨univ,Good.full T,fun _ => 0,
       fun i => borel_const _,?_⟩⟩⟩
    rintro _ _ _ _ _ _ ⟨_,_,u,_⟩
    exact u.elim
  | @insert p P _ _ ih =>
    obtain ⟨a,w⟩ := ih
    refine ⟨16*a,?_⟩
    intro S hs
    obtain ⟨q,hq⟩ := w S hs
    obtain ⟨F,hf,fk,v⟩ := c.planned hs
    obtain ⟨r,hr⟩ := nil_exterior ha hf fk (c.rep p)
    refine ⟨q+r,?_⟩
    intro E he sub T ht
    obtain ⟨A,ga,f,mf,sf⟩ := hq E he sub T ht
    obtain ⟨M,hm,sm,ok⟩ := v E he sub
    obtain ⟨W,d,cuts,g,mg,sg⟩ := hr M hm sm T ht
    refine ⟨_,ga.inter (Good.of_cuts cuts),_,(mg.pair mf).map finProdFinEquiv,?_⟩
    rintro x ⟨hx,ax,bx⟩ y ⟨hy,ay,by'⟩ h e ⟨u,hu,t,eu⟩
    obtain ⟨eg,ef⟩ := Prod.mk.inj (finProdFinEquiv.injective e)
    rcases t with t | t
    · exact c.proj_k (sg x bx y by' eg (ok x hx y hy h p ⟨u,hu,t,eu⟩))
    exact sf x ⟨hx,ax⟩ y ⟨hy,ay⟩ h ef ⟨u,hu,t,eu⟩

theorem Chart.horizontal [K.Normal] [Group.IsNilpotent K] (c : Chart K Y Q)
    (ha : BorelAction G X) (hs : BoundedBy K S) :
    ∃ V q, BoundedBy K V ∧ V ⊆ (K : Set G) ∧
      ∀ E : Set G, E.Finite → E ⊆ S → ∀ T : Set G, Test T →
        ∃ A : Set X, Good T q A ∧ ∃ D : Set G, Test D ∧ D ⊆ V ∧
          ∃ R : X → X → Prop, Cells (Orbit G) R ∧ Visible D R ∧
            (∀ x ∈ A, R x x) ∧
            ∀ x ∈ Y ∩ A, ∀ y ∈ Y ∩ A, Step E x y → Proj c 1 x y → R x y := by
  obtain ⟨F,hf,fk,w⟩ := c.planned hs
  have hor := nil_kernel ha hf fk
  refine ⟨(Subgroup.closure F : Set G),packingConstant (deg (Group.nilpotencyClass K) F.ncard)+1,
    BoundedBy.closure hf fk,fun _ h => (Subgroup.closure_le K).mpr fk h,?_⟩
  intro E he sub T ht
  obtain ⟨M,hm,sm,ok⟩ := w E he sub
  obtain ⟨d,W,b⟩ := hor M hm sm T ht (fun _ _ => Subgroup.mem_top _)
  have ga := Good.of_cuts (W := W) (fun i => ⟨b.measurable i,b.cut i⟩)
  refine ⟨_,ga,M^d,hm.pow d,sub_pow sm d,_,b.rest.cells ha hm ga.meas,
    b.rest.visible hm,fun _ hx => Reach.refl hx,?_⟩
  intro x hx y hy e p
  have s := ok x hx.1 y hy.1 e 1 p
  rw [c.r1,inv_one,one_smul] at s
  exact Reach.tail (Reach.refl hx.2) s hy.2

end Weiss
end
end

/-! ## Pick -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

variable [MeasurableSpace X]
variable {Q : Type*} [Group Q] {P R : Set Q} {c : Chart K Y Q}

variable [Countable G] [StandardBorelSpace X]

theorem Chart.borel (c : Chart K Y Q) (ha : BorelAction G X) (P : Set Q) :
    BorelRel (Proj c P) :=
  Borel.congr (ha.step {g | g ∈ c.L ∧ c.δ g ∈ P}) (by
    intro w
    constructor
    · rintro ⟨g,⟨m,t⟩,e⟩; exact ⟨g,m,t,e⟩
    · rintro ⟨g,m,t,e⟩; exact ⟨g,⟨m,t⟩,e⟩)

theorem BorelAction.pick (ha : BorelAction G X) (hs : Test S) (ma : MeasurableSet A)
    {L : X → X → Prop} (ml : BorelRel L) (vis : Visible S L)
    (ne : ∀ x ∈ A, ∃ y, L x y) :
    ∃ f : X → X, Measurable f ∧ (∀ x ∈ A, L x (f x)) ∧
      ∀ x ∈ A, ∀ y ∈ A, (∀ z, L x z ↔ L y z) → f x = f y := by
  obtain ⟨U,mu,ind,cov⟩ := (ha.adj (hs.pow 2)).pieces
  let p (i : ℕ) (x : X) := ∃ y, L x y ∧ y ∈ U i
  have mp (i : ℕ) : Borel (p i) :=
    ha.ex_orbit (p := fun x y => L x y ∧ y ∈ U i) measurable_id
      (Borel.and ml (measurable_snd (mu i))) (fun _ _ h => (vis h.1).orbit)
  let r (x : X) (g : G) := x ∈ A → L x (g • x) ∧ ∃ i, First p i x ∧ g • x ∈ U i
  have mr (g : G) : Borel (fun x => r x g) :=
    Borel.imp ma ((ml.pull measurable_id (ha g)).and (borel_ex
      (fun i => (borel_first mp i).and (ha g (mu i)))))
  have ex (x : X) : ∃ g, r x g := by
    by_cases h : x ∈ A
    · obtain ⟨y,hy⟩ := ne x h
      obtain ⟨i,hi⟩ := cov y
      obtain ⟨j,hj⟩ := first_exists (P := p) (x := x) ⟨i,y,hy,hi⟩
      obtain ⟨z,hz,u⟩ := hj.1
      obtain ⟨g,hg,e⟩ := vis hz
      exact ⟨g,fun _ => e.symm ▸ (show L x z ∧ ∃ i, First p i x ∧ z ∈ U i
        from ⟨hz,j,hj,u⟩)⟩
    exact ⟨1,fun h' => (h h').elim⟩
  obtain ⟨f,mf,h⟩ := ha.select mr ex
  have hit (x : X) (hx : x ∈ A) : L x (f x) ∧ ∃ i, First p i x ∧ f x ∈ U i := by
    obtain ⟨g,q,e⟩ := h x
    rw [e]; exact q hx
  refine ⟨f,mf,fun x hx => (hit x hx).1,?_⟩
  intro x hx y hy eq
  obtain ⟨u,i,hi,a⟩ := hit x hx
  obtain ⟨v,j,hj,b⟩ := hit y hy
  have same (k : ℕ) : p k x ↔ p k y := exists_congr fun z => and_congr (eq z) Iff.rfl
  have k : i = j := hi.unique ⟨(same _).mpr hj.1,fun l h' u' => hj.2 l h' ((same _).mp u')⟩
  subst j
  apply (ind i).eq a b
  rw [sq]
  exact (vis ((eq _).mpr v)).comp ((vis u).symm hs)

end Weiss
end
end

/-! ## Attach -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

variable [MeasurableSpace X]
variable {Q : Type*} [Group Q] {P R : Set Q} {c : Chart K Y Q}

structure Cluster (c : Chart K Y Q) (B : Set X) (S U : Set G) (P : Set Q) (f : X → X) : Prop where
  meas : Measurable f
  pos : ∀ x ∈ B, f x ∈ B
  step : ∀ x ∈ B, Step U x (f x)
  proj : ∀ x ∈ B, Proj c P x (f x)
  sep : ∀ x ∈ B, ∀ y ∈ B, Step S x y → Proj c P (f x) (f y) → f x = f y

variable {D : Set G} {f g : X → X} {R' : X → X → Prop}

def Attach (c : Chart K Y Q) (A B : Set X) (S : Set G) (P : Set Q) (R' : X → X → Prop)
    (f : X → X) (x y : X) :=
  ∃ a ∈ A, R' x a ∧ ∃ b ∈ B, Step S a b ∧ f b = y ∧ Proj c P a y

def Picks (c : Chart K Y Q) (A B : Set X) (S : Set G) (P : Set Q) (R' : X → X → Prop)
    (f : X → X) (x y : X) :=
  Attach c A B S P R' f x y ∨
    (¬∃ z, Attach c A B S P R' f x z) ∧ R' x y ∧ y ∈ A

def ramp (S D : Set G) := (S*D)*S*(D*S)
def spread (S D U : Set G) := closeTest (D ∪ U ∪ (U*(S*D)))

theorem ramp_test (hs : Test S) (hd : Test D) : Test (ramp S D) := by
  simpa only [ramp,mul_assoc] using hs.sandwich (hd.sandwich hs)

theorem spread_test (hs : Test S) (hd : Test D) (hu : Test U) : Test (spread S D U) :=
  toTest ((hd.fin.union hu.fin).union (hu.fin.mul (hs.fin.mul hd.fin)))

omit [MeasurableSpace X] in
theorem Attach.visible (vis : Visible D R') (step : ∀ b ∈ B, Step U b (f b)) :
    Visible (U*(S*D)) (Attach c A B S P R' f) := by
  rintro x _ ⟨a,_,e,b,hb,h,rfl,_⟩
  exact (step b hb).comp (h.comp (vis e))

theorem Picks.visible (vis : Visible D R') (step : ∀ b ∈ B, Step U b (f b)) :
    Visible (spread S D U) (Picks c A B S P R' f) := by
  rintro x y (h|⟨_,h,_⟩)
  · exact (Attach.visible vis step h).mono (fun _ a => subset_close (.inr a))
  exact (vis h).mono (fun _ a => subset_close (.inl (.inl a)))

theorem Picks.iff (h : Cells (Orbit G) R') (s : R' x y) :
    Picks c A B S P R' f x z ↔ Picks c A B S P R' f y z := by
  have u (w : X) : R' x w ↔ R' y w :=
    ⟨fun m => h.trans (h.symm s) m,fun m => h.trans s m⟩
  simp only [Picks,Attach,u]

variable [Countable G] [StandardBorelSpace X]

theorem Attach.borel (ha : BorelAction G X) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (hr : Cells (Orbit G) R') (mf : Measurable f) : BorelRel (Attach c A B S P R' f) := by
  let J (a y : X) := ∃ b ∈ B, Step S a b ∧ f b = y ∧ Proj c P a y
  have h : BorelRel J := by
    let u (w : X × X) (b : X) := b ∈ B ∧ Step S w.1 b ∧ f b = w.2 ∧ Proj c P w.1 w.2
    refine ha.ex_orbit (p := u) measurable_fst ?_ (fun _ _ v => v.2.1.orbit)
    exact Borel.and (measurable_snd mb)
      (((ha.step S).pull (measurable_fst.comp measurable_fst) measurable_snd).and
        ((borel_equal.pull (mf.comp measurable_snd) (measurable_snd.comp measurable_fst)).and
          ((c.borel ha P).pull (measurable_fst.comp measurable_fst)
            (measurable_snd.comp measurable_fst))))
  let v (w : X × X) (a : X) := a ∈ A ∧ R' w.1 a ∧ J a w.2
  refine ha.ex_orbit (p := v) measurable_fst ?_ (fun _ _ v => hr.inside v.2.1)
  exact Borel.and (measurable_snd ma)
    ((hr.borel.pull (measurable_fst.comp measurable_fst) measurable_snd).and
      (h.pull measurable_snd (measurable_snd.comp measurable_fst)))

theorem Picks.borel (ha : BorelAction G X) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (hr : Cells (Orbit G) R') (vis : Visible D R') (mf : Measurable f)
    (step : ∀ b ∈ B, Step U b (f b)) : BorelRel (Picks c A B S P R' f) := by
  have a : BorelRel (Attach c A B S P R' f) := Attach.borel ha ma mb hr mf
  have b : Borel (fun x => ∃ z, Attach c A B S P R' f x z) :=
    ha.ex_orbit (p := Attach c A B S P R' f) measurable_id a
      (fun _ _ u => (Attach.visible vis step u).orbit)
  exact Borel.or a ((b.not.comp measurable_fst).and
    (Borel.and hr.borel (measurable_snd ma)))

end Weiss
end
end

/-! ## Fuse -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

variable [MeasurableSpace X]
variable {Q : Type*} [Group Q] {P R : Set Q} {c : Chart K Y Q}

variable {D : Set G} {f g : X → X} {R' : X → X → Prop}

structure Added (c : Chart K Y Q) (A B : Set X) (S : Set G) (P : Set Q)
    (R' : X → X → Prop) (f g : X → X) : Prop where
  chosen : ∀ x ∈ A, Picks c A B S P R' f x (g x)
  same : ∀ x ∈ A, ∀ y ∈ A, R' x y → g x = g y
  old : ∀ x ∈ B, g x = f x

theorem Added.near (a : Added c A B S P R' f g) (vis : Visible D R')
    (sk : D ⊆ (K : Set G)) (hp : Test P) (h : Cluster c B (ramp S D) U P f)
    (hx : x ∈ A ∪ B) :
    g x ∈ A ∪ B ∧ Step (spread S D U) x (g x) ∧ Proj c P x (g x) := by
  rcases hx with hx|hx
  · have u := a.chosen x hx
    have v := Picks.visible vis h.step u
    rcases u with ⟨y,_,r,b,hb,_,e,p⟩|⟨_,r,b⟩
    · have k := p.comp (c.proj_k ((vis r).mono sk))
      rw [mul_one] at k
      exact ⟨.inr (e ▸ h.pos b hb),v,k⟩
    exact ⟨.inl b,v,(c.proj_k ((vis r).mono sk)).mono (fun _ h => by rw [mem_one.mp h]; exact hp.one)⟩
  rw [a.old x hx]
  exact ⟨.inr (h.pos _ hx),(h.step x hx).mono (fun _ w => subset_close (.inl (.inr w))),
    h.proj _ hx⟩

def Pulled (S D : Set G) (B : Set X) (f g : X → X) (x : X) :=
  ∃ z ∈ B, Step (S*D) x z ∧ f z = g x

omit [MeasurableSpace X] in
theorem Added.dichotomy (a : Added c A B S P R' f g) (vis : Visible D R')
    (hs : Test S) (hd : Test D) (sk : D ⊆ (K : Set G)) (refl : ∀ x ∈ A, R' x x)
    (hx : x ∈ A ∪ B) :
    Pulled S D B f g x ∨
      x ∈ A ∧ Proj c 1 x (g x) ∧ ∀ y ∈ B, Step S x y → ¬ Proj c P x (f y) := by
  rcases hx with hx|hx
  · rcases a.chosen x hx with ⟨y,_,r,b,hb,e,q,_⟩|⟨u,r,_⟩
    · exact .inl ⟨b,hb,e.comp (vis r),q⟩
    exact .inr ⟨hx,c.proj_k ((vis r).mono sk),
      fun y hy e p => u ⟨f y,x,hx,refl x hx,y,hy,e,rfl,p⟩⟩
  exact .inl ⟨x,hx,(hs.refl x).comp (hd.refl x),(a.old x hx).symm⟩

theorem Added.cluster (a : Added c A B S P R' f g) (mg : Measurable g)
    (vis : Visible D R') (hs : Test S) (hd : Test D) (hp : Test P)
    (sk : D ⊆ (K : Set G)) (refl : ∀ x ∈ A, R' x x)
    (low : ∀ x ∈ A, ∀ y ∈ A, Step S x y → Proj c (P*P) x y → R' x y)
    (h : Cluster c B (ramp S D) U P f) :
    Cluster c (A ∪ B) S (spread S D U) P g := by
  have near := fun {x : X} (hx : x ∈ A ∪ B) => a.near vis sk hp h hx
  refine ⟨mg,fun _ hx => (near hx).1,fun _ hx => (near hx).2.1,
    fun _ hx => (near hx).2.2,?_⟩
  have free (x y : X) (hy : y ∈ A ∪ B) (e : Step S x y) (t : Proj c P (g x) (g y))
      (u : x ∈ A ∧ Proj c 1 x (g x) ∧ ∀ z ∈ B, Step S x z → ¬ Proj c P x (f z)) :
      g x = g y := by
    have j := t.comp u.2.1
    rw [mul_one] at j
    rcases hy with hy|hy
    · exact a.same x u.1 y hy (low x u.1 y hy e
        ((((near (.inl hy)).2.2).symm hp).comp j))
    rw [a.old y hy] at j
    exact (u.2.2 _ hy e j).elim
  intro x hx y hy e t
  rcases a.dichotomy vis hs hd sk refl hx with ⟨b,hb,eb,qb⟩ | u
  · rcases a.dichotomy vis hs hd sk refl hy with ⟨d,hd',ed,qd⟩ | v
    · rw [← qb,← qd] at t ⊢
      obtain ⟨w,u,v⟩ := step_mul.mp eb
      exact h.sep b hb d hd' ((ed.comp e).comp ((u.symm hd).comp (v.symm hs))) t
    exact (free y x hx (e.symm hs) (t.symm hp) v).symm
  exact free x y hy e t u

variable [Countable G] [StandardBorelSpace X]

theorem Cluster.fuse (ha : BorelAction G X) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (d : Disjoint A B) (hr : Cells (Orbit G) R')
    (vis : Visible D R') (hs : Test S) (hd : Test D) (hu : Test U) (hp : Test P)
    (sk : D ⊆ (K : Set G)) (refl : ∀ x ∈ A, R' x x)
    (low : ∀ x ∈ A, ∀ y ∈ A, Step S x y → Proj c (P*P) x y → R' x y)
    (h : Cluster c B (ramp S D) U P f) :
    ∃ g, Cluster c (A ∪ B) S (spread S D U) P g := by
  have ne (x : X) (hx : x ∈ A) : ∃ y, Picks c A B S P R' f x y := by
    by_cases p : ∃ z, Attach c A B S P R' f x z
    · obtain ⟨z,hz⟩ := p
      exact ⟨z,.inl hz⟩
    exact ⟨x,.inr ⟨p,refl x hx,hx⟩⟩
  obtain ⟨u,mu,pick,same⟩ := ha.pick (spread_test hs hd hu) ma
    (Picks.borel ha ma mb hr vis h.meas h.step) (Picks.visible vis h.step) ne
  let g := A.piecewise u f
  have a : Added c A B S P R' f g := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      rw [show g x = u x from piecewise_eq_of_mem _ _ _ hx]; exact pick _ hx
    · intro x hx y hy r
      rw [show g x = u x from piecewise_eq_of_mem _ _ _ hx,
          show g y = u y from piecewise_eq_of_mem _ _ _ hy]
      exact same x hx y hy (fun _ => Picks.iff hr r)
    intro x hx
    exact piecewise_eq_of_notMem _ _ _ (fun k => Set.disjoint_left.mp d k hx)
  exact ⟨g,a.cluster (mu.piecewise ma h.meas) vis hs hd hp sk refl low h⟩

end Weiss
end
end

/-! ## Engine -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

variable [MeasurableSpace X]
variable {Q : Type*} [Group Q] {P R : Set Q} {c : Chart K Y Q}

variable {D : Set G} {f g : X → X} {R' : X → X → Prop}

theorem BoundedBy.ramp [K.Normal] (hs : BoundedBy K S) (hd : BoundedBy K D) :
    BoundedBy K (Weiss.ramp S D) := ((hs.mul hd).mul hs).mul (hd.mul hs)

theorem BoundedBy.spread [K.Normal] (hs : BoundedBy K S) (hd : BoundedBy K D)
    (hu : BoundedBy K U) : BoundedBy K (Weiss.spread S D U) :=
  ((hd.union hu).union (hu.mul (hs.mul hd))).close

theorem ramp_mono (hs : S ⊆ T) (hd : D ⊆ U) : ramp S D ⊆ ramp T U :=
  mul_subset_mul (mul_subset_mul (mul_subset_mul hs hd) hs) (mul_subset_mul hd hs)

theorem spread_mono {W : Set G} (hs : S ⊆ T) (hd : D ⊆ U) (hv : V ⊆ W) :
    spread S D V ⊆ spread T U W := by
  have h := union_subset_union (union_subset_union hd hv) (mul_subset_mul hv (mul_subset_mul hs hd))
  rintro a (e|b|b)
  · exact .inl e
  · exact .inr (.inl (h b))
  exact .inr (.inr (mem_inv.mpr (h (mem_inv.mp b))))

def Stage (c : Chart K Y Q) (P : Set Q) (n : ℕ) (S T E U : Set G) (q : ℕ) :=
  ∃ Z : Set X, Good T q Z ∧
    ∀ A, A ⊆ Y ∩ Z → MeasurableSet A →
      ∀ h : X → ℕ, Fibers h → (∀ x ∈ A, h x < n) →
      (∀ x ∈ A, ∀ y ∈ A, Step E x y → h x = h y → Proj c (P*P) x y → Proj c 1 x y) →
      ∃ f, Cluster c A S U P f

def Engine (c : Chart K Y Q) (P : Set Q) (n : ℕ) (S : Set G) :=
  ∃ E U q, BoundedBy K E ∧ BoundedBy K U ∧
    ∀ V, Test V → V ⊆ S → ∀ T : Set G, Test T →
      ∃ L D, Test L ∧ L ⊆ E ∧ Test D ∧ D ⊆ U ∧ Stage c P n V T L D q

theorem Chart.base (c : Chart K Y Q) (P : Set Q) (S : Set G) :
    Engine c P 0 S := by
  have k : BoundedBy K 1 := .of_fin (Test.unit _).fin
  refine ⟨1,1,0,k,k,fun _ _ _ _ _ => ⟨1,1,Test.unit _,Subset.rfl,Test.unit _,Subset.rfl,
    univ,Good.full _,?_⟩⟩
  intro A _ _ g _ b _
  have ex (x : X) (hx : x ∈ A) : False := Nat.not_lt_zero _ (b x hx)
  exact ⟨id,measurable_id,fun x hx => (ex _ hx).elim,fun x hx => (ex _ hx).elim,
    fun x hx => (ex _ hx).elim,fun x hx => (ex _ hx).elim⟩

variable [Countable G] [StandardBorelSpace X] [K.Normal] [Group.IsNilpotent K]

theorem Chart.engine (c : Chart K Y Q) (ha : BorelAction G X)
    (hp : Test P) (hs : BoundedBy K S) (n : ℕ) : Engine c P n S := by
  induction n generalizing S with
  | zero => exact c.base _ _
  | succ n ih =>
    obtain ⟨D,q,bd,sk,h⟩ := c.horizontal ha hs
    obtain ⟨E,U,r,be,bu,go⟩ := ih (hs.ramp bd)
    refine ⟨S ∪ E,spread S D U,q+r,hs.union be,hs.spread bd bu,?_⟩
    intro V hv sub T ht
    obtain ⟨Z,gz,W,hw,sw,R',hr,vis,refl,low⟩ := h V hv.fin sub T ht
    obtain ⟨L,I,hl,sl,hi,si,Z',gz',fuse⟩ := go _ (ramp_test hv hw) (ramp_mono sub sw) T ht
    refine ⟨V ∪ L,spread V W I,hv.union hl,union_subset_union sub sl,spread_test hv hw hi,
      spread_mono sub sw si,_,gz.inter gz',?_⟩
    intro A sa ma f mf bound sep
    let B := A ∩ {x | f x = n}
    let C := A \ B
    have mb : MeasurableSet B := ma.inter (mf n)
    have mc : MeasurableSet C := ma.diff mb
    have d : Disjoint B C := Set.disjoint_left.mpr (fun _ h k => k.2 h)
    have small (x : X) (hx : x ∈ C) : f x < n := by
      have l := bound x hx.1
      have neq : f x ≠ n := fun e => hx.2 ⟨hx.1,e⟩
      omega
    obtain ⟨u,old⟩ := fuse C (fun _ h => ⟨(sa h.1).1,(sa h.1).2.2⟩) mc f mf small
      (fun x hx y hy e => sep x hx.1 y hy.1 (e.mono subset_union_right))
    have good (x : X) (hx : x ∈ B) (y : X) (hy : y ∈ B) (e : Step V x y)
        (p : Proj c (P*P) x y) : R' x y :=
      low x ⟨(sa hx.1).1,(sa hx.1).2.1⟩ y ⟨(sa hy.1).1,(sa hy.1).2.1⟩ e
        (sep x hx.1 y hy.1 (e.mono subset_union_left)
          ((show f x = n from hx.2).trans (show f y = n from hy.2).symm) p)
    have eq : B ∪ C = A := by
      apply Subset.antisymm (union_subset inter_subset_left sdiff_subset)
      intro x hx
      by_cases h : x ∈ B
      · exact .inl h
      exact .inr ⟨hx,h⟩
    rw [← eq]
    exact Cluster.fuse ha mb mc d hr vis hv hw hi hp (sw.trans sk)
      (fun _ h => refl _ (sa h.1).2.1) good old

theorem Chart.clustering (c : Chart K Y Q) (ha : BorelAction G X)
    (my : MeasurableSet Y) (hp : Test P) (hs : BoundedBy K S) :
    ∃ U q, BoundedBy K U ∧
      ∀ E, Test E → E ⊆ S → ∀ T : Set G, Test T →
        ∃ Z : Set X, Good T q Z ∧ ∃ D, Test D ∧ D ⊆ U ∧
          ∃ f, Cluster c (Y ∩ Z) E D P f := by
  obtain ⟨n,pre⟩ := c.palette ha (hp.fin.mul hp.fin)
  obtain ⟨L,U,q,bl,bu,engine⟩ := c.engine ha hp hs n
  obtain ⟨r,cuts⟩ := pre L bl
  refine ⟨U,q+r,bu,?_⟩
  intro E he sub T ht
  obtain ⟨V,D,hv,sv,hd,sd,A,ga,w⟩ := engine E he sub T ht
  obtain ⟨B,gb,h,mh,p⟩ := cuts V hv.fin sv T ht
  refine ⟨_,ga.inter gb,D,hd,sd,w _ (fun _ k => ⟨k.1,k.2.1⟩)
    (my.inter (ga.meas.inter gb.meas)) _ (mh.map Fin.val) (fun x _ => (h x).isLt) ?_⟩
  intro x hx y hy e u
  exact p x ⟨hx.1,hx.2.2⟩ y ⟨hy.1,hy.2.2⟩ e (Fin.ext u)

end Weiss
end
end

/-! ## Scope -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

variable [MeasurableSpace X]
variable {Q : Type*} [Group Q] {P R : Set Q} {c : Chart K Y Q}

variable {D : Set G} {f g : X → X} {R' : X → X → Prop}

def scope (f : X → X) (A : Set X) (S : Set G) (x : X) :=
  {b | ∃ y ∈ A, Step S x y ∧ f y = b}

omit [MeasurableSpace X] in
theorem scope_fin (hs : S.Finite) : (scope f A S x).Finite := by
  refine (hs.image (fun g => f (g • x))).subset ?_
  rintro _ ⟨y,_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨g,hg,rfl⟩

omit [MeasurableSpace X] in
theorem scope_mono (sub : S ⊆ T) : scope f A S x ⊆ scope f A T x := by
  rintro _ ⟨y,h,e,rfl⟩
  exact ⟨y,h,e.mono sub,rfl⟩

omit [MeasurableSpace X] in
theorem scope_step (e : Step S x y) (n : ℕ) :
    scope f A (S^n) y ⊆ scope f A (S^(n+1)) x := by
  rintro _ ⟨z,h,u,rfl⟩
  exact ⟨z,h,by rw [pow_succ]; exact u.comp e,rfl⟩

omit [MeasurableSpace X] in
theorem scope_mem (hs : Test S) (hx : x ∈ A) : f x ∈ scope f A S x :=
  ⟨x,hx,hs.refl _,rfl⟩

theorem Cluster.count (h : Cluster c A (S*S) U P f) (sub : A ⊆ Y)
    (hs : Test S) (hp : Test P) (hr : Test R) (inc : c.image S ⊆ P)
    (sep : R*R ⊆ P) (pk : (R * (P^3)).ncard ≤ R.ncard * n)
    (hx : x ∈ A) : (scope f A S x).ncard ≤ n := by
  let Z := scope f A S x
  have aux (z : X) (hz : z ∈ Z) :
      ∃ y : X, y ∈ A ∧ Step S x y ∧ f y = z ∧ Proj c (P^3) x z := by
    obtain ⟨y,hy,e,rfl⟩ := hz
    refine ⟨y,hy,e,rfl,?_⟩
    apply ((h.proj y hy).comp ((c.proj (sub hx) (sub hy) e).mono inc)).mono
    rw [← sq]
    exact pow_subset_pow_right hp.one (by decide)
  choose! u ua us ue up using aux
  have ex : ∀ z ∈ Z, ∃ g ∈ c.L, c.δ g ∈ P^3 ∧ g • x = z :=
    fun z hz => up z hz
  choose! g gl gp gs using ex
  let w (b : Q × X) := b.1 * c.δ (g b.2)
  refine le_of_mul_le_mul_left
    (le_trans (show R.ncard * Z.ncard ≤ (R * (P^3)).ncard from ?_) pk) ((ncard_pos hr.fin).mpr ⟨1,hr.one⟩)
  rw [← ncard_prod]
  refine ncard_le_ncard_of_injOn w ?_ ?_ (hr.fin.mul (hp.pow 3).fin)
  · rintro ⟨a,z⟩ ⟨ha,hz⟩
    exact mul_mem_mul ha (gp z hz)
  rintro ⟨a,z⟩ ⟨ha,hz⟩ ⟨b,t⟩ ⟨hb,ht⟩ e
  change a * c.δ (g z) = b * c.δ (g t) at e
  have uδ : c.δ (g t) * (c.δ (g z))⁻¹ = b⁻¹ * a := by
    calc
      _ = b⁻¹ * (b * c.δ (g t)) * (c.δ (g z))⁻¹ := by rw [inv_mul_cancel_left]
      _ = _ := by rw [← e,mul_assoc b⁻¹, mul_inv_cancel_right]
  have p : Proj c P z t := by
    refine ⟨g t * (g z)⁻¹,c.L.mul_mem (gl _ ht) (c.L.inv_mem (gl _ hz)),?_,?_⟩
    · rw [c.mul _ (gl _ ht) _ (c.L.inv_mem (gl _ hz)),c.inv (gl _ hz),uδ]
      exact sep (mul_mem_mul (hr.inv hb) ha)
    rw [mul_smul,inv_smul_eq_iff.mpr (gs z hz).symm,gs t ht]
  have eq := h.sep _ (ua _ hz) _ (ua _ ht) ((us _ ht).comp ((us _ hz).symm hs))
    (by rw [ue _ hz,ue _ ht]; exact p)
  have same : z = t := (ue _ hz).symm.trans (eq.trans (ue _ ht))
  subst t
  obtain rfl := mul_right_cancel e
  rfl

end Weiss
end
end

/-! ## Frozen -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {M : ℕ}

variable {K : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

variable [MeasurableSpace X]
variable {Q : Type*} [Group Q] {P R : Set Q} {c : Chart K Y Q}

variable {D : Set G} {f g : X → X} {R' : X → X → Prop}

theorem scope_flat (hs : Test S) (bound : (scope f A (S^(n+1)) x).ncard ≤ n) :
    ∃ i : Fin (n+1), scope f A (S^(i.val+1)) x ⊆ scope f A (S^i.val) x := by
  by_contra avoid
  have inc (k : ℕ) (b : k < n+1) :
      (scope f A (S^k) x).ncard < (scope f A (S^(k+1)) x).ncard :=
    ncard_lt_ncard ⟨scope_mono (pow_subset_pow_right hs.one (Nat.le_succ k)),
      fun h => avoid ⟨⟨k,b⟩,h⟩⟩ (scope_fin (hs.pow _).fin)
  have go (k : ℕ) (b : k ≤ n+1) : k ≤ (scope f A (S^k) x).ncard := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le b)) (inc _ b))
  exact Nat.not_succ_le_self _ ((go _ le_rfl).trans bound)

def Flat (f : X → X) (A : Set X) (S : Set G) (k : ℕ) :=
  {x | x ∈ A ∧ scope f A (S^(k+1)) x ⊆ scope f A (S^k) x}

theorem flat_equal (hs : Test S) (e : Reach S (Flat f A S n) x y) :
    scope f A (S^n) x = scope f A (S^n) y := by
  induction e with
  | refl => rfl
  | tail h s b ih =>
    rw [ih]
    exact Subset.antisymm ((scope_step (s.symm hs) n).trans b.2)
      ((scope_step s n).trans h.right.2)

def handles (U T : Set G) := closeTest (U*(U*T))

theorem handles_bound [K.Normal] (hu : BoundedBy K U) (ht : BoundedBy K T) :
    BoundedBy K (handles U T) := (hu.mul (hu.mul ht)).close

theorem flat_visible (hs : Test S) (hu : Test U)
    (step : ∀ x ∈ A, Step U x (f x)) (b : n ≤ m) :
    Visible (handles U (S^m)) (Reach S (Flat f A S n)) := by
  intro x y e
  have h := scope_mem (f := f) (hs.pow n) (show y ∈ A from e.right.1)
  rw [← flat_equal hs e] at h
  obtain ⟨z,hz,s,t⟩ := h
  have u := step z hz
  rw [t] at u
  exact (((step _ e.right.1).symm hu).comp (u.comp
    (s.mono (pow_subset_pow_right hs.one b)))).mono subset_close

section
variable [Countable G] [StandardBorelSpace X]

theorem flat_meas (ha : BorelAction G X) (ma : MeasurableSet A) (mf : Measurable f)
    (S : Set G) (n : ℕ) : MeasurableSet (Flat f A S n) := by
  let p (g : G) (x : X) :=
    g ∈ S^(n+1) → g • x ∈ A → ∃ h ∈ S^n, h • x ∈ A ∧ f (h • x) = f (g • x)
  have m (g : G) : Borel (p g) :=
    (borel_const _).imp (Borel.imp (ha g ma) (borel_ex (fun h : G =>
      (borel_const _).and (Borel.and (ha h ma)
        (borel_equal.pull (mf.comp (ha h)) (mf.comp (ha g)))))))
  change Borel (fun x => x ∈ Flat f A S n)
  refine Borel.congr (Borel.and ma (borel_all m)) ?_
  intro x
  constructor
  · rintro ⟨hx,q⟩
    refine ⟨hx,?_⟩
    rintro _ ⟨y,hy,⟨g,hg,rfl⟩,rfl⟩
    obtain ⟨h,t,u,e⟩ := q g hg hy
    exact ⟨_,u,⟨_,t,rfl⟩,e⟩
  rintro ⟨hx,q⟩
  refine ⟨hx,?_⟩
  intro g t u
  obtain ⟨y,hy,⟨h,v,rfl⟩,e⟩ := q ⟨_,u,⟨g,t,rfl⟩,rfl⟩
  exact ⟨h,v,hy,e⟩

theorem flat_cover (ha : BorelAction G X) (my : MeasurableSet Y)
    (hs : Test S) (hu : Test U) {Z : Set X} (gz : Good T q Z)
    (mf : Measurable f) (step : ∀ x ∈ Y ∩ Z, Step U x (f x))
    (bound : ∀ x ∈ Y ∩ Z, (scope f (Y ∩ Z) (S^(n+1)) x).ncard ≤ n) :
    TwoCover (Fin (n+1)) Y S T (handles U (S^(n+1))) q := by
  let R (i : Fin (n+1)) := Reach S (Flat f (Y ∩ Z) S i.val)
  obtain ⟨W,d,hw,r⟩ := gz.cuts
  refine ⟨R,?_,W,d,hw,?_⟩
  · intro i
    have v : Visible (handles U (S^(n+1))) (R i) := flat_visible hs hu step i.isLt.le
    have fin := (toTest (hu.fin.mul (hu.fin.mul (hs.pow (n+1)).fin))).fin
    exact ⟨⟨fun h => h.symm hs,Reach.trans,ha.reach S (flat_meas ha (my.inter gz.meas) mf _ _),
      v.fin fin,Reach.orbit⟩,v,reach_separated⟩
  intro x hx
  by_cases p : ∃ i, x ∈ W i
  · exact .inr p
  have h : x ∈ Y ∩ Z := ⟨hx,r (remaining_iff.mpr ⟨mem_univ _,not_exists.mp p⟩)⟩
  obtain ⟨i,e⟩ := scope_flat hs (bound x h)
  exact .inl ⟨i,Reach.refl ⟨h,e⟩⟩

end

theorem handles_mono (hu : U ⊆ V) (hs : S ⊆ T) : handles U S ⊆ handles V T := by
  have h := mul_subset_mul hu (mul_subset_mul hu hs)
  rintro a (e|b|b)
  · exact .inl e
  · exact .inr (.inl (h b))
  exact .inr (.inr (mem_inv.mpr (h (mem_inv.mp b))))

theorem nil_packing (Q : Type*) [Group Q] [Group.FG Q] [Group.IsNilpotent Q] :
    ∃ n, Packing (⊤ : Subgroup Q) n := by
  obtain ⟨A,hA,a⟩ := (Group.fg_iff (G := Q)).mp inferInstance
  have hs := toTest a
  have e : Subgroup.closure (closeTest A) = ⊤ := top_unique
    (by rw [← hA]; exact Subgroup.closure_mono subset_close)
  have p := nil_poly (K := ⊤) hs.fin hs.one (fun _ _ => Subgroup.mem_top _) le_rfl
  have h := p.packing hs
  rw [e] at h
  exact ⟨_,h⟩

variable [Countable G] [StandardBorelSpace X] [K.Normal] [Group.IsNilpotent K]

theorem Chart.solve (c : Chart K Y Q) (ha : BorelAction G X) (my : MeasurableSet Y)
    (pk : Packing (⊤ : Subgroup Q) n) : H (kernelCaps K) (Fin (n+1)) Y := by
  intro A ba
  have bal : BoundedBy K (A^(n+1)) := (show BoundedBy K A from ba).pow _
  have fl := (c.control bal.1).1
  obtain ⟨P,R,hp,hr,ip,sep,pack⟩ := pk _ (toTest fl) (fun _ _ => Subgroup.mem_top _)
  obtain ⟨V,q,bv,w⟩ := c.clustering ha my hp (bal.mul bal)
  refine ⟨handles V (A^(n+1)),q,handles_bound bv bal,?_⟩
  intro S hs sa T ht
  have ss : S^(n+1) ⊆ A^(n+1) := pow_subset_pow_left sa
  have test : Test ((S^(n+1))*(S^(n+1))) := by rw [← sq]; exact (hs.pow _).pow _
  obtain ⟨Z,gz,U,hu,su,f,h⟩ := w _ test (mul_subset_mul ss ss) T ht
  have inc : c.image (S^(n+1)) ⊆ P :=
    (image_mono (show S^(n+1) ∩ (c.L : Set G) ⊆ A^(n+1) ∩ (c.L : Set G) from fun _ h => ⟨ss h.1,h.2⟩)).trans (subset_close.trans ip)
  refine ⟨_,toTest (hu.fin.mul (hu.fin.mul (hs.pow (n+1)).fin)),handles_mono su ss,
    flat_cover ha my hs hu gz h.meas h.step ?_⟩
  exact fun _ hx => h.count inter_subset_left (hs.pow _) hp hr inc sep pack hx

theorem hyperfinite_nil_extension {P : Type*} [Group P] [Group.IsNilpotent P] [Group.FG P]
    [Countable P] (ha : BorelAction G X) (π : G →* P) (surj : Function.Surjective π)
    (ker : K = π.ker) : Hyperfinite (MulAction.orbitRel G X).r := by
  obtain ⟨R,r⟩ := exists_surjective_nat (Finset G)
  let D (i : ℕ) := {x : X | Pin π (R i) x}
  have m (i : ℕ) : MeasurableSet (D i) := pin_measurable ha π _
  refine hyperfinite_of_domain_covers ha D m ?_ ?_
  · intro x
    obtain ⟨A,u⟩ := pin_cover π x
    obtain ⟨i,rfl⟩ := r A
    exact ⟨i,u⟩
  intro i
  refine with_pin_chart (X := X) surj ker (R i) ?_
  intro Q _ _ _ _ c
  obtain ⟨n,pk⟩ := nil_packing Q
  exact ⟨kernelCaps K,n+1,c.solve ha (m i) pk⟩

/-- Every Borel action of a countable group with nilpotent normal subgroup
and finitely generated nilpotent quotient has a hyperfinite orbit relation.
No freeness assumption or restriction to a conull set is involved. -/
theorem hyperfinite_nil_by_fg_nil (K : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    [Group.IsNilpotent (G ⧸ K)] [Group.FG (G ⧸ K)] (ha : BorelAction G X) :
    Hyperfinite (MulAction.orbitRel G X).r := by
  have : Countable (G ⧸ K) := (QuotientGroup.mk_surjective :
    Function.Surjective (QuotientGroup.mk : G → G ⧸ K)).countable
  exact hyperfinite_nil_extension (K := K) ha (QuotientGroup.mk' K)
    QuotientGroup.mk_surjective (QuotientGroup.ker_mk' K).symm

end Weiss
end
end
