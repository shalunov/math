import IU622RecipientDomains
import IU611Ground
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option maxRecDepth 6500

open IU16410 IU823FO IU622F
namespace IU622Bind
universe u

namespace Expansion
variable {B : Model.{u}} {a b r f g : B.obj}

/-- A relation on omega with its domain marked by the diagonal. -/
def Labels (B : Model.{u}) (r a f : B.obj) : Prop :=
  B.isTrans a ∧
  (∀ x y, B.mem x a → B.mem y a → read B f x = read B f y → x = y) ∧
  (∀ i, B.atPair r i i ↔ ∃ x, B.mem x a ∧ read B f x = i) ∧
  ∀ x y, B.mem x a → B.mem y a →
    (B.atPair r (read B f x) (read B f y) ∧ read B f x ≠ read B f y ↔ B.mem x y)

theorem displayed (la : Labels B r a f) (lb : Labels B r b g) {x : B.obj} (hx : B.mem x a) :
    ∃ y, B.mem y b ∧ read B g y = read B f x :=
  (lb.2.2.1 _).mp ((la.2.2.1 _).mpr ⟨x,hx,rfl⟩)

theorem rigid (la : Labels B r a f) (lb : Labels B r b g) :
    ∀ x y, B.mem x a → B.mem y b → read B f x = read B g y → x = y := by
  let bad := fun x => ∃ y, B.mem y b ∧ read B f x = read B g y ∧ x ≠ y
  obtain ⟨A,ma⟩ := IU823FO.sep (M := B) a (p := bad) (by unfold bad; fo)
  intro u v hu hv ev
  apply Classical.byContradiction
  intro ne
  have ha := (ma u).mpr ⟨hu,v,hv,ev,ne⟩
  obtain ⟨x,sx,minx⟩ := B.foundation A (fun e => B.empty_spec u (e ▸ ha))
  obtain ⟨hx,y,hy,eq,xy⟩ := (ma _).mp sx
  apply xy
  apply B.ext
  intro z
  constructor
  · intro zx
    have hz := la.1 _ hx _ zx
    obtain ⟨w,hw,ew⟩ := displayed la lb hz
    have t := (la.2.2.2 _ _ hz hx).mpr zx
    rw [← ew,eq] at t
    have ez : z = w := Classical.byContradiction fun k =>
      minx z zx ((ma z).mpr ⟨hz,w,hw,ew.symm,k⟩)
    exact ez.symm ▸ (lb.2.2.2 _ _ hw hy).mp t
  · intro zy
    have hz := lb.1 _ hy _ zy
    obtain ⟨w,hw,ew⟩ := displayed lb la hz
    have t := (lb.2.2.2 _ _ hz hy).mpr zy
    rw [← ew,← eq] at t
    have wx := (la.2.2.2 _ _ hw hx).mp t
    have ez : w = z := Classical.byContradiction fun k =>
      minx w wx ((ma w).mpr ⟨hw,z,hz,ew,k⟩)
    exact ez ▸ wx

theorem unique (la : Labels B r a f) (lb : Labels B r b g) : a = b := by
  apply B.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := displayed la lb hx
    exact (rigid la lb _ _ hx hy e.symm).symm ▸ hy
  · intro hx
    obtain ⟨y,hy,e⟩ := displayed lb la hx
    exact (rigid lb la _ _ hx hy e.symm).symm ▸ hy

theorem label_exists (oa : B.Ordinal a) (sm : (native B).AtMost a B.omega) :
    ∃ r, B.mem r (B.power (IU622.box (native B) B.omega B.omega)) ∧ ∃ f, Labels B r a f := by
  obtain ⟨f,m,i⟩ := sm
  let p := fun t => ∃ x y, B.mem x a ∧ B.mem y a ∧ (x = y ∨ B.mem x y) ∧
    t = B.ordered (read B f x) (read B f y)
  obtain ⟨r,mr⟩ := IU823FO.sep (M := B) (IU622.box (native B) B.omega B.omega)
    (p := p) (by unfold p; fo)
  have hit (x y) (hx : B.mem x a) (hy : B.mem y a) (h : x = y ∨ B.mem x y) :
      B.atPair r (read B f x) (read B f y) :=
    (mr _).mpr ⟨IU622.box_mem (zf B) (m.2 _ hx).1 (m.2 _ hy).1,x,y,hx,hy,h,rfl⟩
  refine ⟨r,(B.power_spec _ _).mpr (fun _ w => ((mr _).mp w).1),f,oa.1,i,?_,?_⟩
  · intro j
    constructor
    · intro v
      obtain ⟨x,y,hx,_,_,e⟩ := ((mr _).mp v).2
      exact ⟨x,hx,(op_inj (M := B) e).1.symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact hit _ _ hx hx (.inl rfl)
  intro x y hx hy
  constructor
  · rintro ⟨v,ne⟩
    obtain ⟨z,w,hz,hw,t,e⟩ := ((mr _).mp v).2
    obtain ⟨ex,ey⟩ := op_inj (M := B) e
    obtain rfl := i _ _ hx hz ex
    obtain rfl := i _ _ hy hw ey
    exact t.resolve_left (fun k => ne (congrArg (read B f) k))
  · intro v
    exact ⟨hit _ _ hx hy (.inr v),fun k => IU622.not_mem_self (zf B) y (i _ _ hx hy k ▸ v)⟩

/-- All quantification, including the witness for countability, is internal. -/
def Coded (B : Model.{u}) (r a : B.obj) : Prop :=
  B.Ordinal a ∧ (∃ g, (∀ t, B.mem t g → ∃ x, B.mem x a ∧ t = B.ordered x (read B g x)) ∧
    (∀ x, B.mem x a → B.mem (read B g x) B.omega ∧ B.atPair g x (read B g x)) ∧
    ∀ x y, B.mem x a → B.mem y a → read B g x = read B g y → x = y) ∧ ∃ f, Labels B r a f

theorem coded_def {Γ : Type u} {A : IU823FO.Ctx B Γ} {x y : Γ → B.obj}
    (h : V A x) (k : V A y) : D A (fun z => Coded B (x z) (y z)) := by
  unfold Coded Labels Sets.Ordinal Sets.isTrans Sets.sub Sets.atPair
  fo

/-- The unused omegaOne field of an arbitrary ordinary-AD model need not
already be interpreted. Give it its unique ZF interpretation by Replacement. -/
theorem omega_one (B : Model.{u}) :
    ∃ w, ∀ a, B.mem a w ↔ B.Ordinal a ∧ (native B).AtMost a B.omega := by
  obtain ⟨A,m⟩ := IU823FO.sep (M := B) (B.power (IU622.box (native B) B.omega B.omega))
    (p := fun r => ∃ a, Coded B r a) (by apply D.ex; exact coded_def (V.root B).up (V.last _))
  obtain ⟨w,mw⟩ := IU823FO.replace (M := B) A (f := fun r => pick B.empty (Coded B r))
    (V.pick (r := Coded B) (V.const _) (coded_def (V.root B).up (V.last _)))
  have val {r a} (t : Coded B r a) : pick B.empty (Coded B r) = a := by
    apply pick_spec t
    intro b hb
    obtain ⟨_,la⟩ := t.2.2
    obtain ⟨_,lb⟩ := hb.2.2
    exact unique lb la
  refine ⟨w,fun a => ?_⟩
  rw [mw]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨a,t⟩ := ((m r).mp hr).2
    rw [val t]
    obtain ⟨g,u,v,i⟩ := t.2.1
    exact ⟨t.1,g,⟨u,v⟩,i⟩
  · rintro ⟨oa,sm⟩
    obtain ⟨r,hr,k⟩ := label_exists oa sm
    obtain ⟨g,⟨u,v⟩,i⟩ := sm
    have t : Coded B r a := ⟨oa,⟨g,u,v,i⟩,k⟩
    exact ⟨r,(m _).mpr ⟨hr,a,t⟩,(val t).symm⟩

def interpret (B : Model.{u}) (w : B.obj) : Model.{u} := { B with omegaOne := w }

theorem interpreted {w : B.obj} (hw : ∀ a, B.mem a w ↔ B.Ordinal a ∧ (native B).AtMost a B.omega) :
    IU611.ZF (native (interpret B w)) :=
  ⟨B.ext,B.empty_spec,B.pair_spec,B.union_spec,B.power_spec,B.infinity,B.foundation,
    B.separation,B.replacement,(zf B).application,hw⟩

def data {mode : IU622.Mode} (L : IU622.Data (native B) mode) (w : B.obj) :
    IU622.Data (native (interpret B w)) mode :=
  ⟨L.C,L.κ,L.E,L.D,L.δ,L.F,L.dom,L.cod,L.rowSpace,L.maps,L.cantor,L.rows,L.relations,
   L.equivalences,L.small,L.tagged,L.index,L.finite,L.family,L.functions,L.outputs⟩

end Expansion
end IU622Bind
