import IU841Game822
import IU822Join
import ICAD
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}


def letter (d : Data M) (x y i b : M) : Prop :=
  ∃ k l, d.na k k l ∧ ((l = i ∧ ap x k b) ∨ (sc l i ∧ ap y k b))
def weave (d : Data M) (x y f : M) : Prop := ∀ i b, ap f i b ↔ letter d x y i b

theorem letterDef (d : Data M) {α : Type} {x y i b : (α → M) → M}
    (hx : Form.V x) (hy : Form.V y) (hi : Form.V i) (hb : Form.V b) :
    Form.P (fun v => letter d (x v) (y v) (i v) (b v)) := by
  apply Form.ex
  apply Form.ex
  exact Form.both (Form.naDef d (Form.varAt _) (Form.varAt _) (Form.varAt _))
    (Form.either (Form.both (Form.equal (Form.varAt _) (Form.liftV (Form.liftV hi)))
      (Form.apDef (Form.liftV (Form.liftV hx)) (Form.varAt _) (Form.liftV (Form.liftV hb))))
      (Form.both (Form.scDef (Form.varAt _) (Form.liftV (Form.liftV hi)))
      (Form.apDef (Form.liftV (Form.liftV hy)) (Form.varAt _) (Form.liftV (Form.liftV hb)))))

theorem weaveDef (d : Data M) {α : Type} {x y f : (α → M) → M}
    (hx : Form.V x) (hy : Form.V y) (hf : Form.V f) :
    Form.P (fun v => weave d (x v) (y v) (f v)) := by
  apply Form.all
  apply Form.all
  exact Form.equiv (Form.apDef (Form.liftV (Form.liftV hf)) (Form.varAt _) (Form.varAt _))
    (letterDef d (Form.liftV (Form.liftV hx)) (Form.liftV (Form.liftV hy))
      (Form.varAt _) (Form.varAt _))

theorem letter822 (h : d.ZF) (x y i b : M) :
    IU822Internal.JoinProof.readAt x y i b ↔ letter d x y i b := by
  unfold IU822Internal.JoinProof.readAt letter
  simp only [add822 h,app822,succ822]

theorem evenLetter (h : d.ZF) {k l : M} (a : d.na k k l) (x y b : M) :
    letter d x y l b ↔ ap x k b :=
  (letter822 h _ _ _ _).symm.trans
    ((IU822Internal.JoinProof.even_read (zf822 h) ((add822 h _ _ _).mpr a) _ _ _).trans
      (app822 _ _ _))

theorem oddLetter (h : d.ZF) {k l i : M} (a : d.na k k l) (s : sc l i) (x y b : M) :
    letter d x y i b ↔ ap y k b :=
  (letter822 h _ _ _ _).symm.trans
    ((IU822Internal.JoinProof.odd_read (zf822 h) ((add822 h _ _ _).mpr a)
      ((succ822 _ _).mpr s) _ _ _).trans (app822 _ _ _))

theorem position (h : d.ZF) {i : M} (hi : d.N i) :
    ∃ k l, d.na k k l ∧ (l = i ∨ sc l i) := by
  obtain ⟨k,⟨l,a,s⟩,_⟩ := IU822Internal.JoinProof.position_unique (zf822 h)
    ((nat822 h _).mpr hi)
  exact ⟨k,l,(add822 h _ _ _).mp a,s.imp id (succ822 _ _).mp⟩

theorem playWeave (h : d.ZF) {x y : M} (hx : fn d.N d.N x) (hy : fn d.N d.N y) :
    ∃ f, fn d.N d.N f ∧ weave d x y f := by
  obtain ⟨f,hf,e⟩ := h.graphSet (A := d.w) (B := d.w) (letter d x y)
    (fun hi hb => letterDef d (Form.param _) (Form.param _) hi hb) (by
      rintro i b ⟨k,l,a,⟨rfl,xb⟩|⟨s,yb⟩⟩
      · exact ⟨a.2.2.1,(apTyped hx.1 xb).2⟩
      · exact ⟨nextN h a.2.2.1 s,(apTyped hy.1 yb).2⟩)
  refine ⟨f,⟨hf,?_⟩,e⟩
  intro i hi
  obtain ⟨k,l,a,rfl|s⟩ := position h hi
  · exact (existsUnique_congr fun b =>
      and_congr_right fun _ => (e _ b).trans (evenLetter h a x y b)).mpr (hx.2 k a.1)
  · exact (existsUnique_congr fun b =>
      and_congr_right fun _ => (e _ b).trans (oddLetter h a s x y b)).mpr (hy.2 k a.1)

theorem weaveInjective (h : d.ZF) {x y x' y' f : M}
    (hx : fn d.N d.N x) (hy : fn d.N d.N y) (hx' : fn d.N d.N x') (hy' : fn d.N d.N y')
    (w : weave d x y f) (w' : weave d x' y' f) : x = x' ∧ y = y' := by
  constructor
  · apply graphExt h hx.1 hx'.1
    intro i b
    by_cases hi : d.N i
    · obtain ⟨l,a⟩ := addExists h hi hi
      exact ((w l b).trans (evenLetter h a _ _ _)).symm.trans
        ((w' l b).trans (evenLetter h a _ _ _))
    · exact iff_of_false (fun t => hi (apTyped hx.1 t).1) (fun t => hi (apTyped hx'.1 t).1)
  · apply graphExt h hy.1 hy'.1
    intro i b
    by_cases hi : d.N i
    · obtain ⟨l,a⟩ := addExists h hi hi
      obtain ⟨j,s,_⟩ := h.inductiveNat.2 _ a.2.2.1
      exact ((w j b).trans (oddLetter h a s _ _ _)).symm.trans
        ((w' j b).trans (oddLetter h a s _ _ _))
    · exact iff_of_false (fun t => hi (apTyped hy.1 t).1) (fun t => hi (apTyped hy'.1 t).1)

theorem payoffWeave (h : d.ZF) {A : M} (ha : IU842.rel A (IU842.play d.w) (IU842.play d.w)) :
    ∃ B, (∀ f, E f B → fn d.N d.N f) ∧
      ∀ x y f, fn d.N d.N x → fn d.N d.N y → fn d.N d.N f →
        weave d x y f → (E f B ↔ ap A x y) := by
  obtain ⟨U,hU⟩ := (zf842 h).seqSet
  have hu : ∀ x, E x U ↔ fn d.N d.N x := fun x => (hU x).trans fn842
  have hd : (Set.univ : Set M).Definable₁ Language.graph
      {f | ∃ x y, ap A x y ∧ weave d x y f} := by
    change Form.P (fun v : Fin 1 → M => ∃ x y, ap A x y ∧ weave d x y (v 0))
    apply Form.ex
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
      (weaveDef d (Form.varAt _) (Form.varAt _) (Form.varAt _))
  obtain ⟨B,hb⟩ := h.separation _ hd U
  refine ⟨B,fun f hf => (hu _).mp ((hb _).mp hf).1,?_⟩
  intro x y f hx hy hf hw
  constructor
  · intro e
    obtain ⟨u,v,uv,w⟩ := ((hb f).mp e).2
    have t := apTyped (A := IU842.play d.w) (B := IU842.play d.w) ha uv
    obtain ⟨rfl,rfl⟩ := weaveInjective h hx hy (fn842.mp t.1) (fn842.mp t.2) hw w
    exact uv
  · exact fun e => (hb _).mpr ⟨(hu f).mpr hf,x,y,e,hw⟩
end IU841.Link
