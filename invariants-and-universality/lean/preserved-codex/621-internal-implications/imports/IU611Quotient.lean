import IU611Ordinals

/-! The internal E₀ quotient and its universal property. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

theorem orbitExists {c x : M.obj} (hc : Cantor M c) (hx : M.mem x c) :
    ∃ a, Orbit M c x a := by
  obtain ⟨a,ha⟩ := z.separation (F.tailEq 1 0 2) (push x (env M.omega)) c
  refine ⟨a, fun y => ?_⟩
  rw [ha]
  apply and_congr_right
  intro hy
  have h₁ := (hc _).mp hx
  have h₂ := (hc _).mp hy
  simp only [F.tailEq, F.exH, F.conjH, F.memH, F.allH, F.impH, F.negH, F.edgeH,
    push, env]
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro _
  constructor
  · rintro ⟨_, h, k⟩
    exact (val (graph h₁) h).2.symm.trans (val (graph h₂) k).2
  intro e
  refine ⟨_, (h₁.2 i hi).2, ?_⟩
  rw [e]
  exact (h₂.2 i hi).2

theorem orbitEq {x y c a b : M.obj} (hx : M.mem x c)
    (ha : Orbit M c x a) (hb : Orbit M c y b) : a = b ↔ E0 M x y := by
  constructor
  · rintro rfl
    exact e0Symm (((hb x).mp ((ha x).mpr ⟨hx,e0Refl _⟩)).2)
  intro h
  apply z.ext
  intro t
  rw [ha,hb]
  exact and_congr_right fun _ => ⟨e0Trans (e0Symm h),e0Trans h⟩

theorem projection {c q : M.obj} (hc : Cantor M c) (hq : Quotient M c q) :
    ∃ p, M.Map p c q ∧ M.Onto p c q ∧
      (∀ x, M.mem x c → Orbit M c x (M.app p x)) ∧
      ∀ x y, M.mem x c → M.mem y c → (M.app p x = M.app p y ↔ E0 M x y) := by
  let P := fun (x a : M.obj) => M.mem x c ∧ Orbit M c x a
  have defP : DefRel M P := by
    refine ⟨F.conj (.mem 1 2) (F.orbit 0 2 1 3), push c (env M.omega), fun x a => ?_⟩
    rw [F.conjH, F.memH]
    apply and_congr_right
    intro hx
    exact F.orbitH hc hx rfl
  have ht : ∀ x, M.mem x c → ∃ a, M.mem a q ∧ P x a := by
    intro x hx
    obtain ⟨a,ha⟩ := orbitExists hc hx
    exact ⟨a,(hq a).mpr ⟨x,hx,ha⟩,hx,ha⟩
  obtain ⟨p,hp,h⟩ := makeGraph defP ht
    (fun x hx _ _ _ _ hy ht' => (orbitEq hx hy.2 ht'.2).mpr (e0Refl x))
  refine ⟨p,hp,?_,fun x hx => (h x hx).2,fun x y hx hy =>
    orbitEq hx (h x hx).2 (h y hy).2⟩
  intro a ha
  obtain ⟨x,hx,hax⟩ := (hq _).mp ha
  exact ⟨x,hx,(orbitEq hx (h x hx).2 hax).mpr (e0Refl x)⟩

theorem identity (a : M.obj) : ∃ f, M.Map f a a ∧ ∀ x, M.mem x a → x = M.app f x :=
  makeGraph (P := fun x y => x = y) ⟨.eq 1 0,env a,fun _ _ => Iff.rfl⟩
    (fun _ h => ⟨_,h,rfl⟩) (fun _ _ _ _ _ _ h k => h.symm.trans k)

theorem subsetInj {a b : M.obj} (h : M.sub a b) : M.AtMost a b := by
  obtain ⟨f,hf,e⟩ := identity a
  exact ⟨f, ⟨hf.1,fun x hx => ⟨h _ (hf.2 x hx).1,(hf.2 x hx).2⟩⟩,
    fun x y hx hy k => (e x hx).trans (k.trans (e y hy).symm)⟩

theorem compose {a b c f g : M.obj} (hf : M.Map f a b) (hg : M.Map g b c) :
    ∃ k, M.Map k a c ∧ ∀ x, M.mem x a → M.app k x = M.app g (M.app f x) := by
  let P := fun (x y : M.obj) => ∃ v, M.atPair f x v ∧ M.atPair g v y
  have defP : DefRel M P := by
    refine ⟨F.ex (F.conj (F.edge 3 2 0) (F.edge 4 0 1)), push f (env g), fun x y => ?_⟩
    simp [P, push, env]
  have out (x y) (h : P x y) : y = M.app g (M.app f x) := by
    obtain ⟨v,hv,hy⟩ := h
    rw [← (val (graph hf) hv).2]
    exact (val (graph hg) hy).2
  have ht (x) (hx : M.mem x a) : ∃ y, M.mem y c ∧ P x y := by
    have h := hg.2 _ (hf.2 x hx).1
    exact ⟨_,h.1,_,(hf.2 x hx).2,h.2⟩
  obtain ⟨k,hk,he⟩ := makeGraph defP ht
    (fun _ _ _ _ _ _ h h' => (out _ _ h).trans (out _ _ h').symm)
  exact ⟨k,hk,fun x hx => out _ _ (he x hx)⟩

theorem atMostTrans {a b c : M.obj} (h : M.AtMost a b) (j : M.AtMost b c) :
    M.AtMost a c := by
  obtain ⟨f,hf,hi⟩ := h
  obtain ⟨g,hg,hj⟩ := j
  obtain ⟨k,hk,he⟩ := compose hf hg
  refine ⟨k,hk,fun x y hx hy eq => hi x y hx hy ?_⟩
  rw [he x hx,he y hy] at eq
  exact hj _ _ (hf.2 x hx).1 (hf.2 y hy).1 eq

/-- Descend a graph through the kernel of an internal surjection. No
simultaneous representatives are needed. -/
theorem descend {a b c p f : M.obj} (hp : M.Map p a b) (onto : M.Onto p a b)
    (hf : M.Map f a c) (ker : ∀ x y, M.mem x a → M.mem y a →
      (M.app p x = M.app p y ↔ M.app f x = M.app f y)) :
    M.AtMost b c := by
  let P := fun (x y : M.obj) => ∃ v, M.atPair p v x ∧ M.atPair f v y
  have defP : DefRel M P := by
    refine ⟨F.ex (F.conj (F.edge 3 0 2) (F.edge 4 0 1)), push p (env f), fun x y => ?_⟩
    simp [P, push, env]
  have read (x y) (h : P x y) : ∃ v, M.mem v a ∧ x = M.app p v ∧ y = M.app f v := by
    obtain ⟨v,hv,hy⟩ := h
    exact ⟨v,(val (graph hp) hv).1,(val (graph hp) hv).2,(val (graph hf) hy).2⟩
  have ht (x) (hx : M.mem x b) : ∃ y, M.mem y c ∧ P x y := by
    obtain ⟨v,hv,rfl⟩ := onto x hx
    exact ⟨_,(hf.2 _ hv).1,_,(hp.2 _ hv).2,(hf.2 _ hv).2⟩
  have uni (x) (_ : M.mem x b) (y t) (_ : M.mem y c) (_ : M.mem t c)
      (hy : P x y) (ht' : P x t) : y = t := by
    obtain ⟨v,hv,hvx,rfl⟩ := read _ _ hy
    obtain ⟨u,hu,hux,rfl⟩ := read _ _ ht'
    exact (ker v u hv hu).mp (hvx.symm.trans hux)
  obtain ⟨k,hk,h⟩ := makeGraph defP ht uni
  refine ⟨k,hk,fun x y hx hy e => ?_⟩
  obtain ⟨v,hv,hvx,hv'⟩ := read _ _ (h x hx)
  obtain ⟨u,hu,huy,hu'⟩ := read _ _ (h y hy)
  exact hvx.trans (((ker v u hv hu).mpr (hv'.symm.trans (e.trans hu'))).trans huy.symm)

theorem injectionIff {c q s : M.obj} (hc : Cantor M c) (hq : Quotient M c q) :
    M.AtMost q s ↔ ∃ f, M.Map f c s ∧
      ∀ x y, M.mem x c → M.mem y c → (M.app f x = M.app f y ↔ E0 M x y) := by
  obtain ⟨p,hp,onto,_,ker⟩ := projection hc hq
  constructor
  · rintro ⟨g,hg,inj⟩
    obtain ⟨k,hk,h⟩ := compose hp hg
    refine ⟨k,hk,fun x y hx hy => ?_⟩
    rw [h _ hx,h _ hy,← ker _ _ hx hy]
    exact ⟨inj _ _ (hp.2 _ hx).1 (hp.2 _ hy).1,congrArg (M.app g)⟩
  rintro ⟨f,hf,h⟩
  exact descend hp onto hf (fun x y hx hy => (ker x y hx hy).trans (h x y hx hy).symm)

end IU611
