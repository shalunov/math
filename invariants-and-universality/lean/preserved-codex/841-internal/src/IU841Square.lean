import IU841Parts

/-! Pullback of both integrals. The square input refers only to Cantor
space and a completed raw measure, never to a product with the quotient. -/
open FirstOrder
namespace IU841.Data
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K L R ρ H G f g : M}

def raw (d : Data M) (ρ : M) := d.law (fun a => sub a d.C) ρ
def pull (d : Data M) (ρ R : M) :=
  ∀ a b v, sub a d.Y → spec b (fun t => ∃ y, ap d.q t y ∧ E y a) →
    (ap R a v ↔ ap ρ b v)
def comp (d : Data M) (f g : M) :=
  ∀ x v, ap g x v ↔ ∃ y, ap d.q x y ∧ ap f y v
def layer (X f n i : M) (x : M) := E x X ∧ ∃ y h, ap f x y ∧ ap y n h ∧ E i h

theorem Inputs.compose (h : d.Inputs K) (hf : fn (el d.Y) d.num f) :
    ∃ g, fn (el d.C) d.num g ∧ d.comp f g := by
  obtain ⟨u,hu⟩ := h.zf.union f
  obtain ⟨v,hv⟩ := h.zf.union u
  let F (x a : M) := ∃ y, ap d.q x y ∧ ap f y a
  have b : ∀ x a, F x a → E x d.C ∧ E a v := by
    rintro x a ⟨y,hq,p,hp,i,j,_,hj,hop⟩
    exact ⟨(apTyped h.quotientMap.1 hq).1,(hv a).mpr
      ⟨j,(hu _).mpr ⟨p,hp,(hop _).mpr (.inr rfl)⟩,(hj _).mpr (.inr rfl)⟩⟩
  obtain ⟨g,hr,hg⟩ := h.zf.graphSet F (by
    intro α x y hx hy
    unfold F
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.liftV hx) (Form.varAt _))
      (Form.apDef (Form.param _) (Form.varAt _) (Form.liftV hy))) b
  refine ⟨g,⟨?_,?_⟩,hg⟩
  · intro p hp
    obtain ⟨x,a,hx,_,hop⟩ := hr p hp
    obtain ⟨_,_,ha⟩ := (hg x a).mp ⟨p,hp,hop⟩
    exact ⟨x,a,hx,(apTyped hf.1 ha).2,hop⟩
  · intro x hx
    obtain ⟨y,⟨hy,hq⟩,_⟩ := h.quotientMap.2 x hx
    obtain ⟨a,⟨ha,hf'⟩,_⟩ := hf.2 y hy
    refine ⟨a,⟨ha,(hg x a).mpr ⟨y,hq,hf'⟩⟩,?_⟩
    rintro i ⟨_,hi⟩
    obtain ⟨t,hq',hi'⟩ := (hg x i).mp hi
    obtain rfl := apUnique h.quotientMap hq hq'
    exact apUnique hf hi' hf'

theorem Inputs.layerSet (h : d.Inputs K) (X f n i : M) :
    ∃ a, spec a (layer X f n i) := by
  apply h.zf.separation {x | ∃ y j, ap f x y ∧ ap y n j ∧ E i j} _ X
  change Form.P (fun v : Fin 1 → M => ∃ y j, ap f (v 0) y ∧ ap y n j ∧ E i j)
  apply Form.ex
  apply Form.ex
  exact Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
    (Form.both (Form.apDef (Form.varAt _) (Form.param _) (Form.varAt _))
      (Form.mem (Form.param _) (Form.varAt _)))

theorem Inputs.layerRead (h : d.Inputs K) (hp : d.pull ρ R)
    (hg : d.comp f g) (n i v : M) :
    read R (layer d.Y f n i) v ↔ read ρ (layer d.C g n i) v := by
  obtain ⟨a,ha⟩ := h.layerSet d.Y f n i
  obtain ⟨b,hb⟩ := h.layerSet d.C g n i
  have pre : spec b (fun t => ∃ y, ap d.q t y ∧ E y a) := by
    intro t
    rw [hb t]
    constructor
    · rintro ⟨_,y,j,hgy,hyj,hij⟩
      obtain ⟨z,hq,hfz⟩ := (hg t y).mp hgy
      exact ⟨z,hq,(ha z).mpr ⟨(apTyped h.quotientMap.1 hq).2,y,j,hfz,hyj,hij⟩⟩
    · rintro ⟨z,hq,hz⟩
      obtain ⟨_,y,j,hfy,hyj,hij⟩ := (ha z).mp hz
      exact ⟨(apTyped h.quotientMap.1 hq).1,y,j,(hg t y).mpr ⟨z,hq,hfy⟩,hyj,hij⟩
  have heq := hp a b v (fun _ hh => ((ha _).mp hh).1) pre
  constructor
  · rintro ⟨a',ha',hv⟩
    obtain rfl := h.zf.unique ha ha'
    exact ⟨b,hb,heq.mp hv⟩
  · rintro ⟨b',hb',hv⟩
    obtain rfl := h.zf.unique hb hb'
    exact ⟨a,ha,heq.mpr hv⟩

theorem Inputs.lowerPull (h : d.Inputs K) (hp : d.pull ρ R)
    (hg : d.comp f g) (n r : M) :
    d.lower d.Y R f n r ↔ d.lower d.C ρ g n r := by
  have he : ∀ i, read R (layer d.Y f n i) = read ρ (layer d.C g n i) :=
    fun i => funext fun v => propext (h.layerRead hp hg n i v)
  unfold lower
  have h' : ∀ i, read R (fun x => E x d.Y ∧ ∃ y j, ap f x y ∧ ap y n j ∧ E i j) =
      read ρ (fun x => E x d.C ∧ ∃ y j, ap g x y ∧ ap y n j ∧ E i j) := he
  simp only [h']

theorem Inputs.squareEvent (h : d.Inputs K) (hh : d.event H) :
    ∃ G, rel (el d.C) (el d.C) G ∧
      ∀ x t, ap G x t ↔ ∃ y, ap d.q t y ∧ ap H x y := by
  apply h.zf.graphSet (fun x t => ∃ y, ap d.q t y ∧ ap H x y)
  · intro α x t hx ht
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.liftV ht) (Form.varAt _))
      (Form.apDef (Form.param _) (Form.liftV hx) (Form.varAt _))
  · rintro x t ⟨y,hq,ha⟩
    exact ⟨(apTyped hh ha).1,(apTyped h.quotientMap.1 hq).1⟩

theorem Inputs.rowPull (h : d.Inputs K) (hp : d.pull ρ R) (hh : d.event H)
    (he : ∀ x t, ap G x t ↔ ∃ y, ap d.q t y ∧ ap H x y)
    {a : M} (hr : d.row L R H a) : d.row L ρ G a := by
  obtain ⟨u,hu,hur,hs⟩ := hr
  refine ⟨u,hu,?_,hs⟩
  intro x v hx
  have dA : (Set.univ : Set M).Definable₁ Language.graph {y | ap H x y} :=
    Form.apDef (Form.param H) (Form.param x) (Form.varAt (0 : Fin 1))
  have dB : (Set.univ : Set M).Definable₁ Language.graph {t | ap G x t} :=
    Form.apDef (Form.param G) (Form.param x) (Form.varAt (0 : Fin 1))
  obtain ⟨A,hA⟩ := h.zf.separation _ dA d.Y
  obtain ⟨B,hB⟩ := h.zf.separation _ dB d.C
  have ha : spec A (ap H x) := fun y =>
    (hA y).trans ⟨And.right,fun hy => ⟨(apTyped hh hy).2,hy⟩⟩
  have hb : spec B (ap G x) := by
    intro t
    refine (hB t).trans ⟨And.right,fun ht => ⟨?_,ht⟩⟩
    obtain ⟨_,hq,_⟩ := (he x t).mp ht
    exact (apTyped h.quotientMap.1 hq).1
  have pre : spec B (fun t => ∃ y, ap d.q t y ∧ E y A) :=
    fun t => (hb t).trans ((he x t).trans (exists_congr
      (fun y => and_congr_right fun _ => (ha y).symm)))
  have eq := hp A B v (fun _ hy => ((hA _).mp hy).1) pre
  apply (hur x v hx).trans
  constructor
  · rintro ⟨a',ha',hv⟩
    obtain rfl := h.zf.unique ha ha'
    exact ⟨B,hb,eq.mp hv⟩
  · rintro ⟨b',hb',hv⟩
    obtain rfl := h.zf.unique hb hb'
    exact ⟨A,ha,eq.mpr hv⟩

theorem Inputs.colPull (h : d.Inputs K) (hp : d.pull ρ R)
    (he : ∀ x t, ap G x t ↔ ∃ y, ap d.q t y ∧ ap H x y)
    {b : M} (hc : d.col L R H b) :
    d.integral d.C ρ (fun t => read L (fun x => ap G x t)) b := by
  obtain ⟨u,hu,huc,hs⟩ := hc
  obtain ⟨v,hv,hv'⟩ := h.compose hu
  refine ⟨v,hv,?_,?_⟩
  · intro t z ht
    obtain ⟨y,⟨hy,hq⟩,_⟩ := h.quotientMap.2 t ht
    have eq : (fun x => ap G x t) = (fun x => ap H x y) := by
      apply funext
      intro x
      apply propext
      apply (he _ _).trans
      constructor
      · rintro ⟨j,hj,hxj⟩
        obtain rfl := apUnique h.quotientMap hq hj
        exact hxj
      · exact fun hx => ⟨y,hq,hx⟩
    change ap v t z ↔ read L (fun x => ap G x t) z
    rw [eq,hv' t z]
    apply Iff.trans _ (huc y z hy)
    constructor
    · rintro ⟨j,hj,hu'⟩
      obtain rfl := apUnique h.quotientMap hq hj
      exact hu'
    · exact fun hu' => ⟨y,hq,hu'⟩
  · have eq : (fun r => ∃ n, d.N n ∧ d.lower d.C ρ v n r) =
        (fun r => ∃ n, d.N n ∧ d.lower d.Y R u n r) := by
      exact funext fun r => propext (exists_congr fun n =>
        and_congr_right fun _ => (h.lowerPull hp hv' n r).symm)
    rw [eq]
    exact hs

theorem Inputs.anti (h : d.Inputs K) {a b : M} (ha : d.num a) (hb : d.num b)
    (hab : le a b) (hba : le b a) : a = b := by
  have inc : ∀ u v, d.num u → d.num v → le u v → le v u → sub u v := by
    intro u v hu hv h1 h2 p hp
    obtain ⟨i,x,hi,_,hop⟩ := hu.1.1 p hp
    have hx : ap u i x := ⟨p,hp,hop⟩
    obtain ⟨y,⟨_,hy⟩,_⟩ := hv.1.2 i hi
    have he : x = y := h.zf.ext _ _ fun j => ⟨h1 _ _ _ hx hy j,h2 _ _ _ hy hx j⟩
    obtain rfl := he
    obtain ⟨p',hp',hop'⟩ := hy
    exact h.zf.pairUnique hop' hop ▸ hp'
  exact h.zf.ext _ _ fun i => ⟨inc _ _ ha hb hab hba i,inc _ _ hb ha hba hab i⟩

structure SquareAnalysis (d : Data M) (L : M) : Prop where
  completion : ∀ r, d.law d.bor r → ∃ ρ, d.raw ρ ∧
    (∀ a v, ap r a v → ap ρ a v) ∧
    (∀ a b u v, ap ρ a u → ap ρ b v → sub a b → le u v)
  fubini : ∀ ρ, d.raw ρ → ∀ G, rel (el d.C) (el d.C) G →
    ∀ a b, d.row L ρ G a →
      d.integral d.C ρ (fun t => read L (fun x => ap G x t)) b → a = b

theorem Inputs.pullLaw (h : d.Inputs K) (a : d.SquareAnalysis L)
    (hr : d.represented R) : ∃ ρ, d.raw ρ ∧ d.pull ρ R := by
  obtain ⟨r,hb,ht⟩ := hr.2
  obtain ⟨μ,hm,he,ho⟩ := a.completion r hb
  refine ⟨μ,hm,?_⟩
  intro A B v ha hB
  have hs : sub B d.C := by
    intro t ht'
    obtain ⟨_,hq,_⟩ := (hB t).mp ht'
    exact (apTyped h.quotientMap.1 hq).1
  obtain ⟨x,hx,_⟩ := hr.1.1.2 A ha
  obtain ⟨y,hy,_⟩ := hm.1.2 B hs
  obtain ⟨l,u,hl,hu,h1,h2⟩ := ht A x hx.2
  have hlb : sub l B := fun t hh => (hB t).mpr (h1 _ hh)
  have hbu : sub B u := by
    intro t hh
    obtain ⟨z,hq,hz⟩ := (hB t).mp hh
    exact h2 _ _ hq hz
  have eq := h.anti hx.1 hy.1 (ho _ _ _ _ (he _ _ hl) hy.2 hlb)
    (ho _ _ _ _ hy.2 (he _ _ hu) hbu)
  obtain rfl := eq
  exact ⟨fun hv => apUnique hr.1.1 hx.2 hv ▸ hy.2,
    fun hv => apUnique hm.1 hy.2 hv ▸ hx.2⟩

theorem Inputs.commute (h : d.Inputs K) (a : d.SquareAnalysis L)
    (hr : d.represented R) (hh : d.event H) {u v : M}
    (hu : d.row L R H u) (hv : d.col L R H v) : u = v := by
  obtain ⟨ρ,hρ,hp⟩ := h.pullLaw a hr
  obtain ⟨G,hg,he⟩ := h.squareEvent hh
  exact a.fubini ρ hρ G hg u v (h.rowPull hp hh he hu) (h.colPull hp he hv)

end IU841.Data
