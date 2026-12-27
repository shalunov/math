import SharpMultiplicities

/-!
Sharp multiplicities on prescribed copies. The first copy carries arbitrary
input colors and the second carries the fixed intersection-family witness.
No numerical count is needed for this comparison.
-/
open Set Function CE
namespace IU324
noncomputable section
universe v
variable {n : ℕ} {Y : Type v} {a : Large → Large}

def pushRows (ha : Injective a) : NSet Large n → NSet Large n :=
  fun S => ⟨a '' S.val, S.property.image a ha.injOn⟩

theorem pushRows_injective (ha : Injective a) : Injective (pushRows (n := n) ha) :=
  fun _ _ h => Subtype.ext (image_injective.mpr ha
    (congrArg (fun S : NSet Large n => S.val) h))

theorem push_pack (ha : Injective a) {s : Fin n → Large} (hs : Injective s) :
    pushRows ha (pack s hs) = pack (a ∘ s) (ha.comp hs) :=
  Subtype.ext (range_comp a s).symm

theorem pull_test (ha : Injective a) (f : NSet Large n → Y)
    (z : Fin n ⊕ Fin n → Large) :
    GoodEq (f ∘ pushRows ha) z ↔ GoodEq f (a ∘ z) := by
  constructor
  · rintro ⟨hs,ht,e⟩
    refine ⟨ha.comp hs,ha.comp ht,?_⟩
    simpa only [comp_apply,push_pack,comp_assoc] using e
  · rintro ⟨hs,ht,e⟩
    have h : Injective (z ∘ Sum.inl) := fun _ _ eq => hs (congrArg a eq)
    have k : Injective (z ∘ Sum.inr) := fun _ _ eq => ht (congrArg a eq)
    refine ⟨h,k,?_⟩
    simpa only [comp_apply,push_pack,comp_assoc] using e

theorem pull_regular (ha : Subcopy a) {f : NSet Large n → Y} (hf : Regular f) :
    Regular (f ∘ pushRows ha.1) := by
  obtain ⟨L,hL,compute⟩ := ha.2
  obtain ⟨W,hW,eq⟩ := hf
  let J := Fin n ⊕ Fin n
  let lift : CE.Enum J → CE.Enum J := fun q i => L (q i)
  have hlift : @Measurable _ _ (borel _) (borel _) lift := by
    let : MeasurableSpace Padding.Stream := borel _
    let : BorelSpace Padding.Stream := ⟨rfl⟩
    rw [← BorelSpace.measurable_eq (α := CE.Enum J)]
    exact Measurable.of_eval fun i => hL.comp (measurable_pi_apply (X := fun _ : J => Padding.Stream) i)
  refine ⟨_,hW.preimage hlift,?_⟩
  intro z s hz
  have r : readRows (lift z) = fun i => (a (s i)).val :=
    funext fun i => compute (z i) (s i) (congrFun hz i)
  exact (eq _ _ r).trans (pull_test ha.1 f s).symm

theorem subcopy_compose (ha : Subcopy a) {b : Large → Large} (hb : Subcopy b) :
    Subcopy (a ∘ b) := by
  obtain ⟨L,hL,cL⟩ := ha.2
  obtain ⟨K,hK,cK⟩ := hb.2
  exact ⟨ha.1.comp hb.1,L ∘ K,hL.comp hK,fun z S hz => cL (K z) (b S) (cK z S hz)⟩

theorem pull_countable (ha : Injective a) {f : NSet Large n → Y} (hc : CountableFibers f) :
    CountableFibers (f ∘ pushRows ha) :=
  fun y => (hc y).preimage (pushRows_injective ha)

/-- Matching orders are never selected globally. Every ordering of the
same n rows gives the same family of parameter intersections. -/
theorem parameter_fiber {I : Type} {G : System I} {i : I} {e : Small → Large}
    {f : NSet Large n → Y} (ha : Injective a) (he : Injective e)
    (hc : CountableFibers f) (h : Compares G i e (f ∘ pushRows ha)) (y : Y) :
    ∃ Z : Set (Set C), Z.Finite ∧ (∀ x ∈ Z, x.Countable) ∧
      Nonempty (↥(Fiber f (range (a ∘ e)) y) ↪ Generators n Z) := by
  let F := Fiber f (range (a ∘ e)) y
  by_cases ne : F.Nonempty
  · let u : ↥F := ⟨ne.choose,ne.choose_spec⟩
    choose s hs ex using (fun v : ↥F => present (e := a ∘ e) (S := v.val) v.property.1)
    let U (v : ↥F) := range (fun i => (s v i).val)
    have hin (v : ↥F) : Injective (e ∘ s v) := fun _ _ eq => hs v (congrArg a eq)
    have hv (v : ↥F) : (f ∘ pushRows ha) (pack _ (hin v)) = y := by
      rw [comp_apply,push_pack]
      exact (congrArg f (show pack _ (hs v) = v.val from Subtype.ext (ex v))).trans v.property.2
    have gc (v : ↥F) : cl (U v) = cl (U u) :=
      same_family he (pull_countable ha hc) h (s v) (s u) (hin v) (hin u)
        ((hv v).trans (hv u).symm)
    have hu (v : ↥F) : HasSize n (U v) :=
      ⟨_,fun i j eq => hs v (congrArg (a ∘ e) (Subtype.ext eq)),rfl⟩
    let g : ↥F → Generators n (cl (U u)) := fun v => ⟨U v,hu v,gc v⟩
    refine ⟨cl (U u),finite_cl (hu u).finite,small_cl ?_,⟨⟨g,?_⟩⟩⟩
    · rintro _ ⟨i,rfl⟩
      exact (s u i).property
    · intro v w eq
      have key : U v = U w := congrArg (fun z : Generators n (cl (U u)) => z.val) eq
      have k : range (s v) = range (s w) := by
        apply Set.image_injective.mpr (Subtype.val_injective (p := fun x : Set C => x.Countable))
        rw [← range_comp,← range_comp]
        exact key
      apply Subtype.ext
      apply Subtype.ext
      rw [← ex,← ex,range_comp,range_comp,k]
  · exact ⟨∅,finite_empty,by simp,⟨⟨fun u => (ne ⟨u.val,u.property⟩).elim,
      fun u => (ne ⟨u.val,u.property⟩).elim⟩⟩⟩

/-- The fixed coloring realizes the entire generator space, even in the
original prescribed image. Surjectivity here also excludes extra rows that
did not come from the chosen finite intersection family. -/
theorem all_generators {d : Small → Large} (ha : Injective a) (hd : Injective d)
    (hm : Meets (a ∘ d)) {Z : Set (Set C)} (hc : ∀ x ∈ Z, x.Countable) :
    Nonempty (Generators n Z ≃
      ↥(Fiber (witness (n := n)) (range a) (reads (a ∘ d) '' Z))) := by
  let r := reads (a ∘ d)
  let g := (a ∘ d) ∘ narrow
  let B := {x : Set C | x.Countable}
  have ir : InjOn r B := by
    intro x hx y hy h
    have eq : narrow x = narrow y := (ha.comp hd) (Subtype.ext h)
    exact (narrow_val hx).symm.trans ((congrArg Subtype.val eq).trans (narrow_val hy))
  have ig : InjOn g Z := by
    intro x hx y hy h
    exact ir (hc x hx) (hc y hy) (congrArg Subtype.val h)
  have sub (S : Generators n Z) : S.val ⊆ Z :=
    (self_cl S.val).trans S.property.2.subset
  let F := Fiber (witness (n := n)) (range a) (r '' Z)
  have lands (S : Generators n Z) :
      (⟨g '' S.val,S.property.1.image g (ig.mono (sub S))⟩ : NSet Large n) ∈ F := by
    constructor
    · rintro _ ⟨x,_,rfl⟩
      exact ⟨d (narrow x),rfl⟩
    · change cl (Subtype.val '' (g '' S.val)) = r '' Z
      rw [image_image]
      exact (map_cl hm S.property.1.finite (fun x hx => hc x (sub S hx))).trans
        (congrArg (Set.image r) S.property.2)
  let G : Generators n Z → ↥F := fun S => ⟨_,lands S⟩
  refine ⟨Equiv.ofBijective G ⟨?_,?_⟩⟩
  · intro S T h
    exact Subtype.ext ((ig.image_eq_image_iff (sub S) (sub T)).mp
      (congrArg (fun U : ↥F => U.val.val) h))
  · intro V
    have eg : witness V.val = r '' Z := V.property.2
    obtain ⟨s,hs,he⟩ := V.val.property
    have pre (i : Fin n) : ∃ x ∈ Z, g x = s i := by
      have h : (s i).val ∈ witness V.val :=
        self_cl _ (mem_image_of_mem _ (he ▸ mem_range_self i))
      rw [eg] at h
      obtain ⟨x,hx,e⟩ := h
      exact ⟨x,hx,Subtype.ext e⟩
    choose t ht et using pre
    have ti : Injective t := fun i j h => hs ((et i).symm.trans ((congrArg g h).trans (et j)))
    have ts : range t ⊆ Z := by rintro _ ⟨i,rfl⟩; exact ht i
    have img : g '' range t = V.val.val := by rw [← range_comp,show g ∘ t = s from funext et,he]
    have tc : ∀ x ∈ range t, x.Countable := fun x hx => hc x (ts hx)
    have cg : cl (range t) = Z := by
      apply (ir.image_eq_image_iff (show cl (range t) ⊆ B from fun _ h => small_cl tc _ h)
        (show Z ⊆ B from fun _ h => hc _ h)).mp
      change reads (a ∘ d) '' cl (range t) = _
      rw [← map_cl hm (finite_range t) tc]
      change cl ((Subtype.val ∘ g) '' range t) = r '' Z
      rw [Set.image_comp,img]
      exact eg
    exact ⟨⟨range t,⟨t,ti,rfl⟩,cg⟩,Subtype.ext (Subtype.ext img)⟩

theorem simultaneous_parameters (up : ColorCopy) (ha : Subcopy a)
    {I : Type} [Countable I] {k : I → ℕ} {Out : I → Type v}
    {f : ∀ i, NSet Large (k i) → Out i} (hf : ∀ i, Regular (f i))
    (hc : ∀ i, CountableFibers (f i)) :
    ∃ c, Subcopy c ∧ range c ⊆ range a ∧ ∀ i y,
      ∃ Z : Set (Set C), Z.Finite ∧ (∀ x ∈ Z, x.Countable) ∧
        Nonempty (↥(Fiber (f i) (range c) y) ↪ Generators (k i) Z) := by
  let F (i : I) := f i ∘ pushRows ha.1
  obtain ⟨e,he,G,h⟩ := family_comparison (f := F) up (fun i => pull_regular ha (hf i))
  obtain ⟨hr,_⟩ := copy_restrict he
  refine ⟨a ∘ e ∘ forget,subcopy_compose ha hr,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨e (forget x),rfl⟩
  · intro i y
    obtain ⟨Z,hz,hcZ,⟨j⟩⟩ := parameter_fiber ha.1 he.1 (hc i) (h i) y
    have sub : range (a ∘ e ∘ forget) ⊆ range (a ∘ e) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨forget x,rfl⟩
    let t : ↥(Fiber (f i) (range (a ∘ e ∘ forget)) y) → ↥(Fiber (f i) (range (a ∘ e)) y) :=
      fun v => ⟨v.val,v.property.1.trans sub,v.property.2⟩
    exact ⟨Z,hz,hcZ,⟨(Embedding.mk t (fun _ _ eq => Subtype.ext (congrArg (fun u : ↥(Fiber (f i) (range (a ∘ e)) y) => u.val) eq))).trans j⟩⟩

end
end IU324
