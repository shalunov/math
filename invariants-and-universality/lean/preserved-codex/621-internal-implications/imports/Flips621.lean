import Enumerate621
open IU16410
namespace IU621
universe u

def Flip (M : Sets.{u}) (v x y : M.obj) : Prop :=
  ∀ j, M.mem j y ↔ M.mem j M.omega ∧ ¬ (M.mem j x ↔ M.mem j v)

def Shifted (M : Sets.{u}) (f v x z : M.obj) : Prop :=
  ∃ y, Flip M v x y ∧ M.atPair f y z

def Translate (M : Sets.{u}) (f v g : M.obj) : Prop :=
  ∀ t, M.mem t g ↔ ∃ x z, M.mem x (Cantor M) ∧ Shifted M f v x z ∧ t = M.ordered x z

def PerfectSquares (M : Sets.{u}) : Prop :=
  ∀ P, Perfect M P → ∃ D f, Product M P P D ∧ Chart M P D f ∧
    M.InjOn f (Cantor M) ∧ M.Onto f (Cantor M) D

variable {M : Sets.{u}} {a b c d n v x y z P D f g : M.obj}

theorem ZF.flipDef (_h : ZF M) : D3 M (Flip M) := by
  intro C v x y hv hx hy
  unfold Flip
  apply Ctx.all
  exact Ctx.iff (Ctx.mem C.head (Ctx.lift hy))
    (Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (Ctx.neg (Ctx.iff (Ctx.mem C.head (Ctx.lift hx)) (Ctx.mem C.head (Ctx.lift hv)))))

theorem ZF.flip (h : ZF M) (v x : M.obj) : ∃ y, Flip M v x y := by
  exact h.sep M.omega (P := fun j => ¬ (M.mem j x ↔ M.mem j v))
    (fun C _ hj => Ctx.neg (Ctx.iff (Ctx.mem hj (C.const _)) (Ctx.mem hj (C.const _))))

theorem Flip.real (e : Flip M v x y) (h : ZF M) : M.mem y (Cantor M) :=
  (h.power _ _).mpr (fun _ z => ((e _).mp z).1)

theorem Flip.det (e : Flip M v x y) (h : ZF M) (u : Flip M v x z) : y = z :=
  h.ext _ _ (fun i => (e i).trans (u i).symm)

theorem Flip.undo (e : Flip M v x y) (h : ZF M) (hx : M.mem x (Cantor M)) :
    Flip M v y x := by
  intro j
  by_cases hj : M.mem j M.omega
  · by_cases a : M.mem j x <;> by_cases b : M.mem j v <;> simp [e j,hj,a,b]
  · exact iff_of_false (fun m => hj ((h.power _ _).mp hx _ m)) (fun g => hj g.1)

theorem Flip.near (e : Flip M v x y) (u : Flip M v a b) (r : Near M x n a) :
    Near M y n b := by
  intro i hi
  rw [e i,u i,r _ hi]

theorem ZF.mask (h : ZF M) (cl : EClass M M.empty a) (hy : M.mem y (Cantor M))
    (eq : EZero M x y) : ∃ v, M.mem v a ∧ Flip M v x y := by
  obtain ⟨n,hn,tail⟩ := eq
  obtain ⟨v,ev⟩ := h.flip x y
  refine ⟨v,(cl v).mpr ⟨ev.real h,n,hn,?_⟩,?_⟩
  · intro i hi ni
    exact iff_of_false (h.empty _) (fun e => ((ev i).mp e).2 (tail i hi ni).symm)
  · intro j
    by_cases hj : M.mem j M.omega
    · by_cases a : M.mem j x <;> by_cases b : M.mem j y <;> simp [ev j,hj,a,b]
    · exact iff_of_false (fun m => hj ((h.power _ _).mp hy _ m)) (fun v => hj v.1)

theorem ZF.shiftedDef (h : ZF M) (f : M.obj) : D3 M (Shifted M f) := by
  intro C v x z hv hx hz
  unfold Shifted
  apply Ctx.ex
  exact Ctx.conj (h.flipDef _ _ _ _ (Ctx.lift hv) (Ctx.lift hx) C.head)
    (Ctx.edge h (Ctx.const _ _) C.head (Ctx.lift hz))

theorem ZF.translateDef (h : ZF M) (f : M.obj) : D2 M (Translate M f) := by
  intro C v g hv hg
  unfold Translate
  apply Ctx.all
  refine Ctx.iff (Ctx.mem C.head (Ctx.lift hg)) ?_
  apply Ctx.ex
  apply Ctx.ex
  have x := Ctx.lift C.next.head
  have z := C.next.next.head
  exact Ctx.conj (Ctx.mem x (Ctx.const _ _))
    (Ctx.conj (h.shiftedDef f _ _ _ _ (Ctx.lift (Ctx.lift (Ctx.lift hv))) x z)
      (Ctx.orderedEq h (Ctx.lift (Ctx.lift C.head)) x z))

theorem Chart.translate (ch : Chart M P D f) (h : ZF M) (v : M.obj) :
    ∃ g, Translate M f v g ∧ Chart M P D g ∧ M.mem g (M.power (box M (Cantor M) D)) ∧
      ∀ x y, M.mem x (Cantor M) → Flip M v x y → M.app g x = M.app f y := by
  have dr : D2 M (Shifted M f v) :=
    fun C _ _ hx hz => h.shiftedDef f _ _ _ _ (C.const _) hx hz
  have unique {x y z} (u : Flip M v x y) (e : Shifted M f v x z) : M.app f y = z := by
    obtain ⟨w,uw,ew⟩ := e
    rw [u.det h uw]
    exact (h.map_eval ch.map ew).2
  obtain ⟨g,mg,ev⟩ := h.graph (Cantor M) D dr (by
    intro x _
    obtain ⟨y,u⟩ := h.flip v x
    obtain ⟨hy,ey⟩ := ch.map.2 _ (u.real h)
    exact ⟨_,hy,⟨y,u,ey⟩,fun _ _ e => (unique u e).symm⟩)
  have eval (x y) (hx : M.mem x (Cantor M)) (u : Flip M v x y) : M.app g x = M.app f y :=
    (unique u (ev x hx)).symm
  refine ⟨g,?_,⟨mg,?_,?_⟩,(h.power _ _).mpr ?_,eval⟩
  · intro t
    constructor
    · intro ht
      obtain ⟨x,hx,rfl⟩ := mg.1 t ht
      exact ⟨x,_,hx,ev _ hx,rfl⟩
    · rintro ⟨x,z,hx,e,rfl⟩
      obtain ⟨y,u⟩ := h.flip v x
      exact (h.edge_iff mg _ _).mpr ⟨hx,(eval x y hx u).trans (unique u e)⟩
  · intro x a b n hx ex hn
    obtain ⟨y,u⟩ := h.flip v x
    obtain ⟨m,hm,cont⟩ := ch.cont _ _ _ _ (u.real h) ((eval _ _ hx u).symm.trans ex) hn
    refine ⟨m,hm,?_⟩
    intro z c d hz ez xz
    obtain ⟨w,r⟩ := h.flip v z
    exact cont _ _ _ (r.real h) ((eval _ _ hz r).symm.trans ez) (u.near r xz)
  · intro x a b n hx ex hn
    obtain ⟨y,u⟩ := h.flip v x
    obtain ⟨m,hm,op⟩ := ch.op _ _ _ _ (u.real h) ((eval _ _ hx u).symm.trans ex) hn
    refine ⟨m,hm,?_⟩
    intro c d hc hd ac bd
    obtain ⟨z,hz,yz,ez⟩ := op _ _ hc hd ac bd
    obtain ⟨w,r⟩ := h.flip v z
    exact ⟨w,r.real h,(u.undo h hx).near r yz,(eval _ _ (r.real h) (r.undo h hz)).trans ez⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mg.1 t ht
    exact h.in_box hx (mg.2 _ hx).1

theorem PerfectSquares.coding (homeo : PerfectSquares M) (h : ZF M) : Coding M := by
  intro P pp
  obtain ⟨D,f,prod,ch,inj,onto⟩ := homeo P pp
  obtain ⟨a,cl⟩ := h.hasEclass M.empty
  obtain ⟨p,hp⟩ := h.product a M.omega
  obtain ⟨w,mw,wo⟩ := h.wordList cl hp
  obtain ⟨l,r,ml,mr,pair⟩ := h.projections hp
  obtain ⟨B,mb,eb⟩ := h.comp mw ml
  obtain ⟨s,ms,es⟩ := h.comp mw mr
  obtain ⟨G,mg,eg⟩ := h.graph a (M.power (box M (Cantor M) D)) (h.translateDef f) (by
    intro v _
    obtain ⟨g,tr,_,hg,_⟩ := ch.translate h v
    exact ⟨g,hg,tr,fun _ _ e => h.ext _ _ (fun j => (e j).trans (tr j).symm)⟩)
  have get (v) (hv : M.mem v a) : Chart M P D (M.app G v) ∧
      ∀ x y, M.mem x (Cantor M) → Flip M v x y → M.app (M.app G v) x = M.app f y := by
    obtain ⟨g,tr,cg,_,ev⟩ := ch.translate h v
    have eq := h.ext _ _ (fun j => (eg _ hv j).trans (tr j).symm)
    rw [eq]
    exact ⟨cg,ev⟩
  obtain ⟨L,mL,eL⟩ := h.comp mb mg
  refine ⟨D,f,L,s,prod,ch,inj,onto,mL,ms,?_,?_⟩
  · intro i hi
    rw [eL _ hi]
    exact (get _ (mb.2 _ hi).1).1
  · intro x y m hx hy eq hm
    obtain ⟨v,hv,flip⟩ := h.mask cl hy eq
    obtain ⟨i,hi,ei⟩ := wo _ ((hp.pair h).mpr ⟨hv,hm⟩)
    have e := pair _ (mw.2 _ hi).1
    rw [← eb i hi,← es i hi,ei] at e
    obtain ⟨e₁,e₂⟩ := h.ordered_inj e
    refine ⟨i,hi,e₂.symm,?_⟩
    rw [eL _ hi,← e₁]
    exact (get _ hv).2 _ _ hx flip

end IU621
