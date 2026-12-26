import IU841Membership

/-! The countable-fibre quotient on the internal powerset of omega. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

theorem graphExt (h : d.ZF) {A B A' B' : M → Prop} {f g : M}
    (hf : rel A B f) (hg : rel A' B' g)
    (eq : ∀ x y, ap f x y ↔ ap g x y) : f = g := by
  apply h.ext
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,_,_,op⟩ := hf p hp
    obtain ⟨q,hq,op'⟩ := (eq x y).mp ⟨p,hp,op⟩
    exact h.pairUnique op' op ▸ hq
  · intro hp
    obtain ⟨x,y,_,_,op⟩ := hg p hp
    obtain ⟨q,hq,op'⟩ := (eq x y).mpr ⟨p,hp,op⟩
    exact h.pairUnique op' op ▸ hq

theorem bit (h : d.ZF) (x : M) : E x d.b ↔ x = d.z ∨ x = d.o := by
  simp only [h.two x, h.one x, h.empty x, false_or]

theorem diff (h : d.ZF) : d.z ≠ d.o := by
  have hz := (h.one d.z).mpr (Or.inr rfl)
  exact fun he => (h.empty _).mp (he.symm ▸ hz : E d.z d.z)

def charRel (d : Data M) (a f : M) :=
  sub a d.w ∧ E f d.C ∧ ∀ i, d.N i → (ap f i d.o ↔ E i a)

theorem charDef (d : Data M) {α : Type} {x y : (α → M) → M}
    (hx : Form.V x) (hy : Form.V y) : Form.P (fun v => charRel d (x v) (y v)) := by
  apply Form.both (Form.subDef hx (Form.param _))
  apply Form.both (Form.mem hy (Form.param _))
  apply Form.all
  exact Form.imp (Form.mem (Form.varAt _) (Form.param _))
    (Form.equiv (Form.apDef (Form.liftV hy) (Form.varAt _) (Form.param _))
      (Form.mem (Form.varAt _) (Form.liftV hx)))

theorem fromChar (h : d.Inputs K) {f : M} (hf : E f d.C) :
    ∃! a, charRel d a f := by
  have hd : (Set.univ : Set M).Definable₁ Language.graph {i | ap f i d.o} :=
    Form.apDef (Form.param _) (Form.varAt (0 : Fin 1)) (Form.param _)
  obtain ⟨a,ha⟩ := h.zf.separation _ hd d.w
  refine ⟨a,⟨fun i hi => ((ha _).mp hi).1,hf,fun i hi =>
    ⟨fun hi' => (ha _).mpr ⟨hi,hi'⟩,fun hi' => ((ha _).mp hi').2⟩⟩,?_⟩
  intro b hb
  exact h.zf.ext _ _ fun i => (Iff.trans
    ⟨fun hi => ⟨hb.1 _ hi,(hb.2.2 i (hb.1 _ hi)).mpr hi⟩,
      fun hi => (hb.2.2 i hi.1).mp hi.2⟩ (ha i).symm)

theorem sameBit (h : d.Inputs K) {f g i : M} (hf : E f d.C) (hg : E g d.C)
    (hi : d.N i) (he : ap f i d.o ↔ ap g i d.o) :
    ∀ x, ap f i x ↔ ap g i x := by
  have aux : ∀ f g, E f d.C → E g d.C → (ap f i d.o ↔ ap g i d.o) →
      ∀ x, ap f i x → ap g i x := by
    intro f g hf hg eq x hx
    have ff := (h.cantor f).mp hf
    have gg := (h.cantor g).mp hg
    rcases (bit h.zf _).mp (apTyped ff.1 hx).2 with ex | ex
    · obtain ⟨y,⟨hy,hy'⟩,_⟩ := gg.2 i hi
      rcases (bit h.zf _).mp hy with ey | ey
      · exact (ey.trans ex.symm) ▸ hy'
      · exact (diff h.zf (ex.symm.trans (apUnique ff hx (eq.mpr (ey ▸ hy'))))).elim
    · rw [ex] at hx ⊢
      exact eq.mp hx
  exact fun x => ⟨aux f g hf hg he x,aux g f hg hf he.symm x⟩

theorem toChar (h : d.Inputs K) {a : M} (ha : sub a d.w) :
    ∃! f, charRel d a f := by
  classical
  let F (i y : M) := d.N i ∧ E y d.b ∧ (y = d.o ↔ E i a)
  have hd : ∀ {α : Type} {x y : (α → M) → M}, Form.V x → Form.V y →
      Form.P (fun v => F (x v) (y v)) :=
    fun hx hy => Form.both (Form.mem hx (Form.param _))
      (Form.both (Form.mem hy (Form.param _))
        (Form.equiv (Form.equal hy (Form.param _)) (Form.mem hx (Form.param _))))
  obtain ⟨f,hf,fe⟩ := h.zf.graphSet (A := d.w) (B := d.b) F hd
    (fun _ _ t => ⟨t.1,t.2.1⟩)
  have ff : E f d.C := by
    apply (h.cantor f).mpr
    refine ⟨hf,fun i hi => ?_⟩
    by_cases e : E i a
    · have ho := (bit h.zf d.o).mpr (.inr rfl)
      exact ⟨d.o,⟨ho,(fe _ _).mpr ⟨hi,ho,iff_of_true rfl e⟩⟩,
        fun _ y => ((fe _ _).mp y.2).2.2.mpr e⟩
    · have hz := (bit h.zf d.z).mpr (.inl rfl)
      exact ⟨d.z,⟨hz,(fe _ _).mpr ⟨hi,hz,iff_of_false (diff h.zf) e⟩⟩,
        fun _ y => ((bit h.zf _).mp y.1).resolve_right
          (fun eq => e (((fe _ _).mp y.2).2.2.mp eq))⟩
  have cf : charRel d a f := ⟨ha,ff,fun i hi =>
    ⟨fun x => ((fe _ _).mp x).2.2.mp rfl,fun x =>
      (fe _ _).mpr ⟨hi,(bit h.zf _).mpr (.inr rfl),iff_of_true rfl x⟩⟩⟩
  refine ⟨f,cf,fun g cg => ?_⟩
  have gf := (h.cantor _).mp cg.2.1
  refine graphExt h.zf gf.1 hf fun i x => ?_
  by_cases hi : d.N i
  · exact sameBit h cg.2.1 ff hi ((cg.2.2 i hi).trans (cf.2.2 i hi).symm) _
  · exact iff_of_false (fun t => hi (apTyped gf.1 t).1) (fun t => hi (apTyped hf t).1)


def moved (d : Data M) (g r : M) :=
  ∀ a y, ap r a y ↔ ∃ f, charRel d a f ∧ ap g f y

theorem move (h : d.Inputs K) {g B : M} {A : M → Prop}
    (hg : fn A (el B) g) :
    ∃ r, moved d g r ∧ fn (fun a => ∃ f, charRel d a f ∧ A f) (el B) r := by
  obtain ⟨P,hP⟩ := h.zf.power d.w
  let F (a y : M) := ∃ f, charRel d a f ∧ ap g f y
  have hd : ∀ {α : Type} {x y : (α → M) → M}, Form.V x → Form.V y →
      Form.P (fun v => F (x v) (y v)) := by
    intro α x y hx hy
    apply Form.ex
    exact Form.both (charDef d (Form.liftV hx) (Form.varAt _))
      (Form.apDef (Form.param _) (Form.varAt _) (Form.liftV hy))
  obtain ⟨r,hr,he⟩ := h.zf.graphSet (A := P) (B := B) F hd (by
    rintro a y ⟨f,cf,hf⟩
    exact ⟨(hP a).mpr cf.1,(apTyped hg.1 hf).2⟩)
  refine ⟨r,he,?_,?_⟩
  · intro p hp
    obtain ⟨a,y,_,hy,op⟩ := hr _ hp
    obtain ⟨f,cf,hf⟩ := (he a y).mp ⟨p,hp,op⟩
    exact ⟨a,y,⟨f,cf,(apTyped hg.1 hf).1⟩,hy,op⟩
  · rintro a ⟨f,cf,af⟩
    obtain ⟨y,⟨hy,hf⟩,_⟩ := hg.2 f af
    refine ⟨y,⟨hy,(he a y).mpr ⟨f,cf,hf⟩⟩,?_⟩
    intro t ht'
    obtain ⟨u,cu,hu⟩ := (he a t).mp ht'.2
    have e := (toChar h cf.1).unique cu cf
    exact apUnique hg (e ▸ hu : ap g f t) hf

theorem quotient842 (h : d.Inputs K) {P : M} (hp : spec P (fun a => sub a d.w)) :
    ∃ r, moved d d.q r ∧ IU842.fn r (el P) (el d.Y) ∧ IU842.ontoCount d.w d.Y r := by
  obtain ⟨r,hr,hf⟩ := move h h.quotientMap
  have dom : (fun a => ∃ f, charRel d a f ∧ el d.C f) = el P := by
    funext a
    apply propext
    constructor
    · rintro ⟨f,hf,_⟩
      exact (hp _).mpr hf.1
    · intro ha
      obtain ⟨f,cf,_⟩ := toChar h ((hp _).mp ha)
      exact ⟨f,cf,cf.2.1⟩
  rw [dom] at hf
  refine ⟨r,hr,fn842.mpr hf,?_⟩
  intro y hy
  obtain ⟨⟨f,qf⟩,g,hg,ig⟩ := h.fibers y hy
  obtain ⟨a,ca,_⟩ := fromChar h (apTyped h.quotientMap.1 qf).1
  obtain ⟨u,hu,fu⟩ := move (B := d.w) h hg
  have dom' : (fun a => ∃ f, charRel d a f ∧ ap d.q f y) = (fun a => IU842.G r a y) :=
    funext fun a => propext (hr a y).symm
  rw [dom'] at fu
  refine ⟨⟨a,(hr a y).mpr ⟨f,ca,qf⟩⟩,u,fn842.mpr fu,?_⟩
  intro x b i hx hb
  obtain ⟨v,cv,gv⟩ := (hu x i).mp hx
  obtain ⟨t,ct,gt⟩ := (hu b i).mp hb
  obtain rfl := ig v t i gv gt
  exact (fromChar h cv.2.1).unique cv ct

end IU841.Link
