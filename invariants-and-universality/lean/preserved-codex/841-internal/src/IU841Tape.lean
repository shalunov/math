import IU841Common

/-! Common test and inclusion arguments over an internal Cantor square. -/
open FirstOrder
namespace IU841.Data
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K L T V D Z : M}

/-- The event of agreement of two sections is in the model, even if the
quotient map has no regularity. Only first-order separation is used. -/
theorem Inputs.agreementEvent (h : d.Inputs K) (T : M) :
    ∃ W, rel (el d.C) (el d.C) W ∧
      ∀ s t, ap W s t ↔ E s d.C ∧ E t d.C ∧
        read K (fun y => E y d.Y ∧ ¬ (d.hit T s y ↔ d.hit T t y)) d.O := by
  apply h.zf.graphSet (fun s t => E s d.C ∧ E t d.C ∧
    read K (fun y => E y d.Y ∧ ¬ (d.hit T s y ↔ d.hit T t y)) d.O)
  · intro α x y hx hy
    apply Form.both (Form.mem hx (Form.param _))
    apply Form.both (Form.mem hy (Form.param _))
    unfold read spec
    apply Form.ex
    apply Form.both
    · apply Form.all
      exact Form.equiv (Form.mem (Form.varAt _) (Form.varAt _))
        (Form.both (Form.mem (Form.varAt _) (Form.param _))
          (Form.neg (Form.equiv
            (Form.hitDef _ _ (Form.liftV (Form.liftV hx)) (Form.varAt _))
            (Form.hitDef _ _ (Form.liftV (Form.liftV hy)) (Form.varAt _)))))
    · exact Form.apDef (Form.param _) (Form.varAt _) (Form.param _)
  · exact fun _ _ hh => ⟨hh.1,hh.2.1⟩

theorem Inputs.twoTests (h : d.Inputs K) (ht : d.test L T) (hv : d.test L V) :
    ∃ f, fn d.N (d.test L) f ∧ ap f d.z T ∧ ap f d.o V := by
  obtain ⟨u,hu⟩ := h.zf.pairing T V
  let F (i a : M) := d.N i ∧ ((i = d.z ∧ a = T) ∨ (i ≠ d.z ∧ a = V))
  have ht' : ∀ i a, F i a → E i d.w ∧ E a u := by
    rintro i a ⟨hi, h | h⟩
    · exact ⟨hi,(hu _).mpr (.inl h.2)⟩
    · exact ⟨hi,(hu _).mpr (.inr h.2)⟩
  obtain ⟨f,hr',hf⟩ := h.zf.graphSet F (by
    intro α i a hi ha
    exact Form.both (Form.mem hi (Form.param _))
      (Form.either (Form.both (Form.equal hi (Form.param _)) (Form.equal ha (Form.param _)))
        (Form.both (Form.neg (Form.equal hi (Form.param _))) (Form.equal ha (Form.param _))))) ht'
  have hn : d.o ≠ d.z := by
    intro he
    have hh := (h.zf.one d.z).mpr (.inr rfl)
    rw [he] at hh
    exact (h.zf.empty _).mp hh
  have ho : d.N d.o := by
    obtain ⟨j,hj,hj'⟩ := h.zf.inductiveNat.2 _ h.zf.inductiveNat.1
    rw [h.zf.unique h.zf.one hj]
    exact hj'
  refine ⟨f,⟨?_,?_⟩,(hf _ _).mpr ⟨h.zf.inductiveNat.1,.inl ⟨rfl,rfl⟩⟩,
    (hf _ _).mpr ⟨ho,.inr ⟨hn,rfl⟩⟩⟩
  · intro p hp
    have hr : rel (el d.w) (el u) f := hr'
    obtain ⟨i,a,hi,ha,hop⟩ := hr p hp
    refine ⟨i,a,hi,?_,hop⟩
    rcases (hu _).mp ha with rfl | rfl
    · exact ht
    · exact hv
  · intro i hi
    by_cases he : i = d.z
    · refine ⟨T,⟨ht,(hf _ _).mpr ⟨hi,.inl ⟨he,rfl⟩⟩⟩,?_⟩
      intro a ha
      exact ((hf i a).mp ha.2).2.elim And.right (fun k => (k.1 he).elim)
    · refine ⟨V,⟨hv,(hf _ _).mpr ⟨hi,.inr ⟨he,rfl⟩⟩⟩,?_⟩
      intro a ha
      exact ((hf i a).mp ha.2).2.elim (fun k => (he k.1).elim) And.right

def row (d : Data M) (L K H : M) := d.integral d.C L (fun x => read K (ap H x))
def col (d : Data M) (L K H : M) :=
  d.integral d.Y K (fun y => read L (fun x => ap H x y))
def event (d : Data M) := rel (el d.C) (el d.Y)

/-- Unfilled analytic inputs. Row comparison concerns arbitrary internal
relations. The last field is the null-section consequence of a product
law on the two *tapes*. No product measure on C × Y occurs. -/
structure TapeAnalysis (d : Data M) (L K : M) : Prop where
  ideals : d.Ideals L K
  total : ∀ A, d.event A → ∃ a, d.row L K A a
  ordered : ∀ A B a b, d.event A → d.event B →
    (∀ x y, ap A x y → ap B x y) → d.row L K A a → d.row L K B b →
    le a b ∧ (le b a → d.AE L (fun x => d.Null K (diff (ap B x) (ap A x))))
  changeTape : ∀ p r, d.evenOdd p r → ∀ g, g = p ∨ g = r →
    ∀ A B a, d.event A → d.event B → lifted g A B → d.row L K A a → d.row L K B a
  sections : ∀ p r, d.evenOdd p r → ∀ W, rel (el d.C) (el d.C) W →
    d.AE L (fun x => ∃ s t, ap p x s ∧ ap r x t ∧ ap W s t) →
      ∃ t, E t d.C ∧ d.AE L (fun s => ap W s t)

/-- The internal code operations used below. The approximating sequence
does not require a maximizer, even at one member of its range. -/
structure CodeInputs (d : Data M) (L K : M) : Prop where
  approximate : ∃ f, fn d.N (d.test L) f ∧
    ∀ a, d.num a →
      (∀ n U u, ap f n U → d.score L K U u → le u a) →
      ∀ V v, d.test L V → d.score L K V v → le v a
  combine : ∀ f, fn d.N (d.test L) f → ∃ U, d.test L U ∧
    ∀ n V, ap f n V → d.covers U V
  split : ∃ p r, d.evenOdd p r
  inverse : ∀ p r, d.evenOdd p r → ∀ g, g = p ∨ g = r →
    ∀ T, d.test L T → ∃ V, d.test L V ∧ d.isPull g T V

theorem scoreOfRow {H a : M} (he : ∀ x y, ap H x y ↔ E x d.C ∧ d.hit T x y)
    (hr : d.row L K H a) : d.score L K T a := by
  obtain ⟨f,hf,hg,hs⟩ := hr
  refine ⟨f,hf,?_,hs⟩
  intro x y hx
  have hxy : ap H x = d.hit T x := funext fun i => propext
    ((he x i).trans ⟨And.right, fun h' => ⟨hx,h'⟩⟩)
  change ap f x y ↔ read K (d.hit T x) y
  rw [← hxy]
  exact hg _ _ hx

theorem scoreExists (h : d.Inputs K) (a : d.TapeAnalysis L K) (T : M) :
    ∃ t, d.score L K T t := by
  obtain ⟨H,hH,he⟩ := h.hitEvent T
  obtain ⟨t,ht⟩ := a.total H hH
  exact ⟨t,scoreOfRow he ht⟩

theorem shadow (h : d.Inputs K) (a : d.TapeAnalysis L K) {u v : M}
    (hc : d.covers T V) (hu : d.score L K T u) (hv : d.score L K V v) :
    le v u ∧ (le u v → d.AE L (fun x => d.Null K (diff (d.hit T x) (d.hit V x)))) := by
  obtain ⟨H,hH,he,hr⟩ := h.eventIntegral L T K u hu
  obtain ⟨G,hG,hg,hs⟩ := h.eventIntegral L V K v hv
  have inc : ∀ x y, ap G x y → ap H x y := by
    intro x y hx
    obtain ⟨hx',hy⟩ := (hg x y).mp hx
    exact (he x y).mpr ⟨hx',hc x hx' y hy⟩
  obtain ⟨hl,hn⟩ := a.ordered G H v u hG hH inc hs hr
  refine ⟨hl,fun hle => (hn hle).mono ?_⟩
  intro x hx hnull
  exact hnull.mono fun y hy => ⟨(he _ _).mpr ⟨hx,hy.1⟩,
    fun h' => hy.2 ((hg _ _).mp h').2⟩

theorem firstOptimum (h : d.Inputs K) (a : d.TapeAnalysis L K) (c : d.CodeInputs L K) :
    ∃ T s, d.Optimal L K T s := by
  obtain ⟨f,hf,ha⟩ := c.approximate
  obtain ⟨T,ht,hm⟩ := c.combine f hf
  obtain ⟨s,hs⟩ := scoreExists h a T
  refine ⟨T,s,ht,hs,?_⟩
  have hb := ha s (integralNum hs)
    (fun n U u hU hu => (shadow h a (hm n U hU) hs hu).1)
  intro V hv
  obtain ⟨v,hh⟩ := scoreExists h a V
  exact ⟨v,hh,hb V v hv hh⟩

theorem pairCover (h : d.Inputs K) (c : d.CodeInputs L K)
    (ht : d.test L T) (hv : d.test L V) :
    ∃ U, d.test L U ∧ d.covers U T ∧ d.covers U V := by
  obtain ⟨f,hf,ht',hv'⟩ := h.twoTests ht hv
  obtain ⟨U,hU,hu⟩ := c.combine f hf
  exact ⟨U,hU,hu _ _ ht',hu _ _ hv'⟩

theorem pullScore (h : d.Inputs K) (a : d.TapeAnalysis L K) {p r g v : M}
    (he : d.evenOdd p r) (hg : g = p ∨ g = r)
    (hi : d.isPull g T V) (ht : d.score L K T v) : d.score L K V v := by
  obtain ⟨H,hH,hx,hr⟩ := h.eventIntegral L T K v ht
  obtain ⟨B,hB,hb⟩ := h.hitEvent V
  have hgf : fn (el d.C) (el d.C) g := hg.elim (fun e => e.symm ▸ he.1)
    (fun e => e.symm ▸ he.2.1)
  apply scoreOfRow hb
  apply a.changeTape p r he g hg H B v hH hB _ hr
  intro x s hs y
  obtain ⟨h1,h2⟩ := apTyped hgf.1 hs
  exact (hb x y).trans ((and_iff_right h1).trans
    ((hi _ _ hs _).trans ((and_iff_right h2).symm.trans (hx s y).symm)))

theorem optimalDifference (h : d.Inputs K) (a : d.TapeAnalysis L K)
    (c : d.CodeInputs L K) {s : M} (ht : d.Optimal L K T s) (hv : d.test L V) :
    d.AE L (fun x => d.Null K (diff (d.hit V x) (d.hit T x))) := by
  obtain ⟨U,hu,hut,huv⟩ := pairCover h c ht.1 hv
  obtain ⟨u,hs,hle⟩ := ht.2.2 U hu
  refine ((shadow h a hut hs ht.2.1).2 hle).mono ?_
  intro x hx hn
  exact hn.mono (fun y hy => ⟨huv x hx y hy.1,hy.2⟩)

theorem independentSections (h : d.Inputs K) (a : d.TapeAnalysis L K)
    (c : d.CodeInputs L K) {s : M} (ht : d.Optimal L K T s) :
    ∃ t, E t d.C ∧
      d.AE L (fun x => d.Null K (apart (d.hit T x) (d.hit T t))) := by
  obtain ⟨p,r,he⟩ := c.split
  obtain ⟨A,ha,ha'⟩ := c.inverse p r he p (.inl rfl) T ht.1
  obtain ⟨B,hb,hb'⟩ := c.inverse p r he r (.inr rfl) T ht.1
  obtain ⟨U,hu,hua,hub⟩ := pairCover h c ha hb
  obtain ⟨u,hs,hle⟩ := ht.2.2 U hu
  have na := (shadow h a hua hs (pullScore h a he (.inl rfl) ha' ht.2.1)).2 hle
  have nb := (shadow h a hub hs (pullScore h a he (.inr rfl) hb' ht.2.1)).2 hle
  obtain ⟨W,hw,hw'⟩ := h.agreementEvent T
  have hw0 : d.AE L (fun x => ∃ i j, ap p x i ∧ ap r x j ∧ ap W i j) := by
    refine (a.ideals.inter na nb).mono ?_
    intro x hx hn
    obtain ⟨i,⟨hi,hpi⟩,_⟩ := he.1.2 x hx
    obtain ⟨j,⟨hj,hrj⟩,_⟩ := he.2.1.2 x hx
    refine ⟨i,j,hpi,hrj,(hw' i j).mpr ⟨hi,hj,?_⟩⟩
    obtain ⟨D,hD,hd⟩ := h.sectionSet T j
    have heq : d.hit T j = el D := funext fun y => propext (hd y).symm
    rw [heq]
    change d.same K T i D
    apply h.nullToSame a.ideals
    apply (a.ideals.merge hn.1 hn.2).mono
    intro y hy
    by_cases ht' : d.hit T i y
    · have hay := (ha' _ _ hpi y).mpr ht'
      exact .inr ⟨hua x hx y hay,fun hby =>
        hy ⟨fun _ => (hd _).mpr ((hb' _ _ hrj _).mp hby),fun _ => ht'⟩⟩
    · have hdy : E y D := Classical.byContradiction fun hd' =>
        hy ⟨fun hh => (ht' hh).elim,fun hh => (hd' hh).elim⟩
      have hby := (hb' _ _ hrj y).mpr ((hd y).mp hdy)
      exact .inl ⟨hub x hx y hby,fun hay => ht' ((ha' _ _ hpi _).mp hay)⟩
  obtain ⟨t,ht',hn⟩ := a.sections p r he W hw hw0
  refine ⟨t,ht',hn.mono ?_⟩
  intro x _ hx
  obtain ⟨n,hn',h0⟩ := ((hw' _ _).mp hx).2.2
  refine ⟨n,h0,?_⟩
  intro y hy
  apply (hn' y).mpr
  refine ⟨?_,hy⟩
  by_contra hf
  exact hy ⟨fun hh => (hf (h.hitType hh)).elim,fun hh => (hf (h.hitType hh)).elim⟩

theorem commonAndAvoidance (h : d.Inputs K) (a : d.TapeAnalysis L K)
    (c : d.CodeInputs L K) :
    ∃ T D Z s, d.Optimal L K T s ∧ d.AB L K T D Z ∧ d.Avoids L K D ∧
      ∀ η, d.ac K η → d.AB L η T D Z ∧ d.Avoids L η D := by
  obtain ⟨T,s,ht⟩ := firstOptimum h a c
  obtain ⟨D,Z,hab⟩ := commonOfIndependent h a.ideals ht.1 (independentSections h a c ht)
  have hav := avoidsOfOptimal h a.ideals hab (fun _ hv => optimalDifference h a c ht hv)
  exact ⟨T,D,Z,s,ht,hab,hav,fun _ hac => ⟨hab.transfer hac,hav.transfer hac⟩⟩

end IU841.Data
