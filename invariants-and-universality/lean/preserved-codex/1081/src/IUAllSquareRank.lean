import IUAllSquareMaps

/-!
Rank an internally ordered set in an ordinal. A partial ranking is
certified locally at each entry: earlier arguments have smaller ranks,
and every smaller rank occurs earlier. These two requirements persist
under unions. Thus the union of all ground partial rankings is itself
a ground partial ranking, and adding a single admissible pair to this
union gives no new entries.

For a well-order whose proper initial segments are too small to receive
an injection from the ordinal, this maximal relation ranks every point.
-/

set_option autoImplicit false
noncomputable section

namespace IU1081.Square
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies


structure SmallOrder (M A D R : Z) : Prop where
  dom : A ∈ M
  cod : D ∈ M
  rel : R ∈ M
  ord : D.IsOrdinal
  trans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, pair x y ∈ R → pair y z ∈ R → pair x z ∈ R
  tri : ∀ x ∈ A, ∀ y ∈ A, pair x y ∈ R ∨ x = y ∨ pair y x ∈ R
  wf : WellFounded (fun x y : ↥A => pair x.val y.val ∈ R)
  small : ∀ x ∈ A, ∃ C ∈ M, (∀ t ∈ A, pair t x ∈ R → t ∈ C) ∧ ¬ Emb M D C

def Local (A R F x y : Z) : Prop :=
  (∀ t ∈ A, pair t x ∈ R → ∃ u ∈ y, pair t u ∈ F) ∧
  (∀ u ∈ y, ∃ t ∈ A, pair t x ∈ R ∧ pair t u ∈ F)

def Good (A D R F : Z) : Prop :=
  ∀ x ∈ A, ∀ y ∈ D, pair x y ∈ F → Local A R F x y

def goodF (A D R F : Tm) : Fm :=
  Ab A fun x => Ab D fun y => pack x y ∊ₘ F ⟹ₘ
    (Ab A fun t => pack t x ∊ₘ R ⟹ₘ Eb y fun u => pack t u ∊ₘ F) ∧ₘ
    (Ab y fun u => Eb A fun t => pack t x ∊ₘ R ∧ₘ pack t u ∊ₘ F)

variable {M A D R F G x y : Z}

theorem Local.mono (h : Local A R F x y) (sub : F ⊆ G) : Local A R G x y := by
  constructor
  · intro t ht e
    obtain ⟨u,hu,p⟩ := h.1 _ ht e
    exact ⟨u,hu,sub p⟩
  · intro u hu
    obtain ⟨t,ht,e,p⟩ := h.2 _ hu
    exact ⟨t,ht,e,sub p⟩

theorem saturate (B : BoundedOps M) (a : A ∈ M) (d : D ∈ M) (r : R ∈ M) :
    ∃ G ∈ M, Good A D R G ∧ ∀ x ∈ A, ∀ y ∈ D, Local A R G x y → pair x y ∈ G := by
  obtain ⟨U,hU,pow⟩ := B.power _ (B.prod a d)
  let V := ZFSet.sep (Good A D R) U
  have hV : V ∈ M := B.transfer (goodF (arg 1) (arg 2) (arg 3) (arg 0) 0) (by decide)
    [A,D,R] (by simp [a,d,r]) hU _ (fun _ _ => Iff.rfl)
  let G := sUnion V
  have hG := B.sUnion hV
  have sub : G ⊆ prod A D := by
    intro e he
    obtain ⟨F,hF,h⟩ := mem_sUnion.mp he
    exact (pow _ (B.transitive.mem_trans hF hV)).mp (mem_sep.mp hF).1 h
  have g : Good A D R G := by
    intro x hx y hy he
    obtain ⟨F,hF,h⟩ := mem_sUnion.mp he
    have f : Good A D R F := (mem_sep.mp hF).2
    exact (f x hx y hy h).mono (fun {_} he' => mem_sUnion.mpr ⟨F,hF,he'⟩)
  refine ⟨G,hG,g,?_⟩
  intro x hx y hy l
  have hxy := B.pair (B.transitive.mem_trans hx a) (B.transitive.mem_trans hy d)
  have hi : insert (pair x y) G ∈ M := by
    rw [insert_eq]
    exact B.union (B.singleton hxy) hG
  refine mem_sUnion.mpr ⟨_,mem_sep.mpr ⟨(pow _ hi).mpr ?_,?_⟩,mem_insert _ _⟩
  · intro e he
    rcases mem_insert_iff.mp he with rfl | h
    · exact pair_mem_prod.mpr ⟨hx,hy⟩
    · exact sub h
  · intro t ht u hu he
    have incl : G ⊆ insert (pair x y) G := fun {_} h => mem_insert_of_mem _ h
    rcases mem_insert_iff.mp he with eq | h
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      exact l.mono incl
    · exact (g t ht u hu h).mono incl

theorem Good.unique (g : Good A D R G) (o : D.IsOrdinal) :
    ∀ x ∈ A, ∀ y ∈ D, ∀ z ∈ D, pair x y ∈ G → pair x z ∈ G → y = z := by
  have no : ∀ y ∈ D, ∀ x ∈ A, pair x y ∈ G → ∀ z ∈ y, pair x z ∉ G := by
    intro b
    induction b using mem_wf.induction with
    | h y ih =>
      intro hy x hx e z hz p
      obtain ⟨t,ht,lt,f⟩ := (g _ hx _ hy e).2 z hz
      obtain ⟨u,hu,q⟩ := (g _ hx _ (o.mem_trans hz hy) p).1 t ht lt
      exact ih z hz (o.mem_trans hz hy) t ht f u hu q
  intro x hx y hy z hz e p
  rcases (o.mem hy).mem_trichotomous (o.mem hz) with lt | eq | gt
  · exact (no z hz x hx p y lt e).elim
  · exact eq
  · exact (no y hy x hx e z gt p).elim

theorem Good.injective (g : Good A D R G) (o : SmallOrder M A D R) :
    ∀ y ∈ D, ∀ x ∈ A, ∀ z ∈ A, pair x y ∈ G → pair z y ∈ G → x = z := by
  have no (y : Z) (hy : y ∈ D) (x : Z) (hx : x ∈ A) (z : Z) (hz : z ∈ A)
      (e : pair x y ∈ G) (p : pair z y ∈ G) (lt : pair x z ∈ R) : False := by
    obtain ⟨w,hw,f⟩ := (g _ hz _ hy p).1 x hx lt
    exact mem_irrefl y ((g.unique o.ord _ hx _ (o.ord.mem_trans hw hy) _ hy f e) ▸ hw)
  intro y hy x hx z hz e p
  rcases o.tri _ hx _ hz with lt | eq | gt
  · exact (no _ hy _ hx _ hz e p lt).elim
  · exact eq
  · exact (no _ hy _ hz _ hx p e gt).elim

/-- If every ordinal occurred before x, reversing the graph on that
initial segment would put an injection into the forbidden rectangle. -/
theorem gap (B : BoundedOps M) (o : SmallOrder M A D R) (hG : G ∈ M)
    (g : Good A D R G) (hx : x ∈ A) :
    ∃ y ∈ D, ¬ ∃ t ∈ A, pair t x ∈ R ∧ pair t y ∈ G := by
  obtain ⟨C,hC,bound,small⟩ := o.small _ hx
  by_contra! cover
  apply small
  obtain ⟨F,hF,f⟩ := relation B o.cod hC [A,R,x,G]
    (by simp [o.dom,o.rel,B.transitive.mem_trans hx o.dom,hG])
    (fun y t => t ∊ₘ arg 3 ∧ₘ pack t (arg 5) ∊ₘ arg 4 ∧ₘ pack t y ∊ₘ arg 6)
    (by decide) (fun y t => t ∈ A ∧ pair t x ∈ R ∧ pair t y ∈ G) (fun _ _ _ => Iff.rfl)
  refine ⟨F,hF,?_,?_,?_⟩
  · intro y hy
    obtain ⟨t,ht,e,p⟩ := cover _ hy
    have hc := bound t ht e
    exact ⟨t,hc,(f _ hy _ hc).mpr ⟨ht,e,p⟩⟩
  · intro y hy t ht z hz e p
    obtain ⟨ta,_,ty⟩ := (f _ hy _ ht).mp e
    obtain ⟨za,_,zy⟩ := (f _ hy _ hz).mp p
    exact g.injective o _ hy _ ta _ za ty zy
  · intro t ht y hy z hz e p
    obtain ⟨ta,_,ty⟩ := (f _ hy _ ht).mp e
    obtain ⟨_,_,tz⟩ := (f _ hz _ ht).mp p
    exact g.unique o.ord _ ta _ hy _ hz ty tz

theorem rankOrder (B : BoundedOps M) (o : SmallOrder M A D R) : Emb M A D := by
  obtain ⟨G,hG,g,sat⟩ := saturate B o.dom o.cod o.rel
  refine ⟨G,hG,?_,g.unique o.ord,g.injective o⟩
  suffices ∀ x : ↥A, ∃ y ∈ D, pair x.val y ∈ G from fun x hx => this ⟨x,hx⟩
  intro x
  induction x using o.wf.induction with
  | h x ih =>
    let S : Set Z := {y | y ∈ D ∧ ¬ ∃ t ∈ A, pair t x.val ∈ R ∧ pair t y ∈ G}
    obtain ⟨y,⟨hy,skip⟩,least⟩ := mem_wf.has_min S (gap B o hG g x.property)
    refine ⟨y,hy,sat _ x.property _ hy ⟨?_,?_⟩⟩
    · intro t ht lt
      obtain ⟨u,hu,e⟩ := ih ⟨t,ht⟩ lt
      rcases (o.ord.mem hu).mem_trichotomous (o.ord.mem hy) with h | h | h
      · exact ⟨u,h,e⟩
      · exact (skip ⟨t,ht,lt,h ▸ e⟩).elim
      · obtain ⟨z,hz,p,q⟩ := (g _ ht _ hu e).2 y h
        exact (skip ⟨z,hz,o.trans _ hz _ ht _ x.property p lt,q⟩).elim
    · intro u hu
      exact by_contra fun h => least u ⟨o.ord.mem_trans hu hy,h⟩ hu

end IU1081.Square
