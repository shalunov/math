import IU4103Prefix
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

structure PrefixGeometry (Q a P : V) : Prop where
  family : fam P (el a)
  refl : ∀ i, i ∈ a → ∀ x, row Q a x → rel P i x x
  symm : ∀ i, i ∈ a → ∀ x y, rel P i x y → rel P i y x
  trans : ∀ i, i ∈ a → ∀ x y z, rel P i x y → rel P i y z → rel P i x z
  top : ∀ x y, row Q a x → row Q a y → meet P a x y → x = y
  forward : ∀ u v d, ord u → ord v → sub u a → sub v a → ¬ sub v u → tail u v d →
    ∀ A, cls (row Q a) (meet P u) A → emb (cls (el A) (meet P v)) (row Q d)

theorem subOfLe {v a : V} (ha : ord a) (h : le v a) : sub v a := by
  rcases h with h|h
  · exact ha.1 _ h
  · subst v; exact fun _ k => k

theorem subSup {j S u θ a : V} (ha : ord a)
    (g : graph j (el θ) (fun v => le v a)) (h : sup j S u) : sub u a := by
  intro x hx
  obtain ⟨i,v,_,hv,k⟩ := (h x).mp hx
  exact subOfLe ha (typed g hv).2 x k

theorem ordSup {j S u θ a : V} (ha : ord a)
    (g : graph j (el θ) (fun v => le v a)) (h : sup j S u) : ord u := by
  refine ⟨?_,fun x hx => ha.2 x (subSup ha g h x hx)⟩
  intro x hx y hy
  obtain ⟨i,v,hi,hv,k⟩ := (h x).mp hx
  have tv : tr v := by
    rcases (typed g hv).2 with l|l
    · exact ha.2 _ l
    · exact l.symm ▸ ha.1
  exact (h y).mpr ⟨i,v,hi,hv,tv x k y hy⟩

theorem reverseTail {u v d : V} (h : sub v u) (t : tail u v d) : void d := by
  obtain ⟨_,f,g,_,_⟩ := t
  intro x hx
  obtain ⟨y,k⟩ := total g hx
  have m := (typed g k).2
  exact m.2 (h _ m.1)

theorem singletonEmb (H : ZF V) {A B : V → Prop} {c d : V}
    (h : ∀ x, A x → x = c) (hc : A c) (hd : B d) : emb A B := by
  obtain ⟨p,hp⟩ := pairExists H c d
  obtain ⟨f,hf⟩ := H.2.2.2.1 p p
  have m : ∀ q, q ∈ f → q = p := fun q hq => ((hf q).mp hq).elim id id
  have e : ∀ x y, val f x y → x = c ∧ y = d := by
    rintro x y ⟨q,hq,k⟩
    exact pairInj k ((m q hq).symm ▸ hp)
  refine ⟨f,⟨fun q hq => ⟨c,d,hc,hd,(m q hq).symm ▸ hp⟩,?_⟩,
    fun x y z k l => (e x z k).1.trans (e y z l).1.symm⟩
  intro x hx
  have eq := h _ hx
  subst x
  exact ⟨d,fun y => ⟨fun k => (e c y k).2,fun hy =>
    ⟨p,(hf p).mpr (.inl rfl),hy.symm ▸ hp⟩⟩⟩

theorem intervalUpper (H : ZF V) {Q a P u v d A w L C E : V}
    (ha : ord a) (ht : tower w a L C E Q) (G : PrefixGeometry Q a P)
    (ou : ord u) (ov : ord v) (hu : sub u a) (hv : sub v a) (t : tail u v d)
    (cl : cls (row Q a) (meet P u) A) :
    emb (cls (el A) (meet P v)) (row Q d) := by
  by_cases h : sub v u
  · obtain ⟨x,hx,c⟩ := cl
    have xd : x ∈ A := (c x).mpr ⟨hx,fun i hi => G.refl i (hu _ hi) x hx⟩
    have whole (y : V) (hy : y ∈ A) (z : V) (hz : z ∈ A) : meet P v y z := by
      intro i hi
      exact G.trans i (hv _ hi) y x z (G.symm i (hv _ hi) x y
        (((c y).mp hy).2 i (h i hi))) (((c z).mp hz).2 i (h i hi))
    have va := reverseTail h t
    have da : le d a := by
      by_cases nv : void a
      · exact .inr (ext H fun z => ⟨fun hz => (va z hz).elim,fun hz => (nv z hz).elim⟩)
      obtain ⟨r,hr,k⟩ := H.2.1 a nv
      have er := ext H (a := d) (b := r) fun z =>
        ⟨fun hz => (va z hz).elim,fun hz => (k z hz (ha.1 r hr z hz)).elim⟩
      exact .inl (er.symm ▸ hr)
    have dd : row Q d d := ((ht.2.2.2 d da).2.2 d).mpr (.inl ⟨va,va⟩)
    refine singletonEmb (c := A) H ?_ ⟨x,xd,fun z =>
      ⟨fun hz => ⟨hz,whole x xd z hz⟩,fun hz => hz.1⟩⟩ dd
    rintro B ⟨y,hy,k⟩
    exact ext H fun z => (k z).trans ⟨fun hz => hz.1,fun hz => ⟨hz,whole y hy z hz⟩⟩
  · exact G.forward u v d ou ov hu hv h t A cl

/-- Send a member of a fixed class to its singleton. This uses only
the separating property at the top rank. -/
theorem topEmbedding (H : ZF V) {Q a P u A : V} (G : PrefixGeometry Q a P)
    (cl : cls (row Q a) (meet P u) A) : emb (el A) (cls (el A) (meet P a)) := by
  obtain ⟨r,_,c⟩ := cl
  obtain ⟨f,g,e⟩ := makeGraph (A := el A) (B := cls (el A) (meet P a))
    H ⟨A,fun _ => Iff.rfl⟩ (fun x y => two y x x)
    (ex (both (pairF 1 2 0) (twoF 0 2 2))) (fun _ => A)
    (by intros; simp only [exS,andS,pairS,twoS,push]) (by
      intro x y hx h
      have dx := ((c x).mp hx).1
      refine ⟨x,hx,fun z => (h z).trans ⟨fun k => ?_, fun k =>
        .inl (G.top x z dx ((c z).mp k.1).1 k.2).symm⟩⟩
      have eq : z = x := k.elim id id
      subst z
      exact ⟨hx,fun i hi => G.refl i hi x dx⟩) (by
      intro x _
      obtain ⟨b,hb⟩ := H.2.2.2.1 x x
      exact ⟨b,fun y => ⟨fun k => ext H fun z => (k z).trans (hb z).symm,
        fun k => k.symm ▸ hb⟩⟩)
  refine ⟨f,g,?_⟩
  intro x y z k l
  exact ((((e y z).mp l).2 x).mp ((((e x z).mp k).2 x).mpr (.inl rfl))).elim id id
end IU4103
