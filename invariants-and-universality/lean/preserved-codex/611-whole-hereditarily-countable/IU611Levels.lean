import IU611FiniteMeet

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Cross (M : Sets.{u}) (r f g : M.obj) :=
  ∀ i j x y, M.atPair f i x → M.atPair g j y → M.atPair r x y

def Row (M : Sets.{u}) (r a n f : M.obj) :=
  M.Map f (M.power n) a ∧ Cross M r f f

def Stage (M : Sets.{u}) [ZF M] (r a u n p : M.obj) :=
  p ≠ M.empty ∧ OD M u u p ∧ ∀ f, M.mem f p → Row M r a n f

def Stages (M : Sets.{u}) [ZF M] (r a u n b : M.obj) :=
  ∀ p, M.mem p b ↔ Stage M r a u n p

theorem rowD {r a n f : α → M.obj} (hr : E.V r) (ha : E.V a) (hn : E.V n) (hf : E.V f) :
    L.D E (fun i => Row M (r i) (a i) (n i) (f i)) := by
  apply L.D.congr (P:=fun i => ∃ b, b = M.power (n i) ∧ M.Map (f i) b (a i) ∧ Cross M (r i) (f i) (f i))
  · unfold Cross;repeat' first | apply L.D.power | foStep
  exact fun _ => ⟨fun ⟨_,rfl,w⟩ => w,fun w => ⟨_,rfl,w⟩⟩

theorem stageD {r a u n p : α → M.obj} (hr : E.V r) (ha : E.V a) (hu : E.V u)
    (hn : E.V n) (hp : E.V p) : L.D E (fun i => Stage M (r i) (a i) (u i) (n i) (p i)) := by
  unfold Stage OD;repeat' first | apply rowD | apply L.D.relativeOD | foStep

theorem stagesExist (r a u n : M.obj) : ∃ b, Stages M r a u n b := by
  obtain ⟨d,h⟩ := powerMaps (M.power n) a
  obtain ⟨s,k⟩ := separate (M.power d) (P:=Stage M r a u n)
    (by apply stageD <;> repeat' foStep)
  exact ⟨_,fun _ => (k _).trans (and_iff_right_of_imp
    (fun m => (z.power_spec ..).mpr (fun _ v => (h _).mpr (m.2.2 _ v).1)))⟩

theorem Stage.restrict (h : Stage M r a u n p) (sub : M.sub q p) (oq : OD M u u q)
    (e : M.mem x q) : Stage M r a u n q :=
  ⟨fun l => z.empty_spec _ (l ▸ e),oq,fun _ w => h.2.2 _ (sub _ w)⟩

theorem Row.entry (h : Row M r a n f) (s : M.sub i n) :
    M.mem (M.app f i) a ∧ M.atPair f i (M.app f i) :=
  h.1.2 _ ((z.power_spec ..).mpr s)

theorem Row.real (h : Row M r a n f) (e : M.atPair f i x) : M.mem x a := by
  obtain ⟨v,rfl⟩ := val (graph h.1) e
  exact (h.1.2 _ v).1

theorem Row.index (h : Row M r a n f) (e : M.atPair f i x) : M.sub i n :=
  (z.power_spec ..).mp (val (graph h.1) e).1

theorem startingStage (e : EquivalenceOn M c r) (sub : M.sub a c) (oa : OD M u u a)
    (hx : M.mem x a) : ∃ p, Stage M r a u M.empty p := by
  obtain ⟨b,hb⟩ := powerMaps (M.power M.empty) a
  let P := fun f => ∀ i j y z, M.atPair f i y → M.atPair f j z → y = z
  obtain ⟨p,l⟩ := separate b (P:=P) (by unfold P;repeat' foStep)
  have spec (f) : M.mem f p ↔ M.Map f (M.power M.empty) a ∧ P f := by rw [l,hb]
  obtain ⟨f,m,w⟩ := makeGraph (a:=M.power M.empty) (P:=fun _ y => y = x)
    (by apply L.D.binary;repeat' foStep) (fun _ _ => ⟨_,hx,rfl⟩)
    (fun _ _ _ _ _ _ a b => a.trans b.symm)
  have pf : P f := by
    intro i j y z e d
    obtain ⟨u,rfl⟩ := val (graph m) e
    obtain ⟨v,rfl⟩ := val (graph m) d
    exact (w _ u).trans (w _ v).symm
  have op : OD M u u p := by
    apply odFrom oa (P:=fun a p => ∀ f, M.mem f p ↔
      ∃ b, (∀ i, M.mem i b ↔ M.sub i M.empty) ∧ M.Map f b a ∧ P f)
    · intro α E A B ha hb;unfold P;repeat' pureStep
    have q (f) : M.mem f p ↔ ∃ b, (∀ i, M.mem i b ↔ M.sub i M.empty) ∧ M.Map f b a ∧ P f := by
      rw [spec]
      refine ⟨fun w => ⟨_,fun _ => z.power_spec ..,w⟩,?_⟩
      rintro ⟨b,k,w⟩
      have e := z.ext b (M.power M.empty) (fun i => (k i).trans (z.power_spec ..).symm)
      exact e ▸ w
    exact fun _ => ⟨fun h => z.ext _ _ (fun i => (h i).trans (q i).symm),fun eq => eq.symm ▸ q⟩
  refine ⟨p,fun s => z.empty_spec _ (s ▸ (spec _).mpr ⟨m,pf⟩),op,?_⟩
  intro g hg
  obtain ⟨mg,k⟩ := (spec _).mp hg
  refine ⟨mg,?_⟩
  intro i j y z hy hz
  obtain rfl := k _ _ _ _ hy hz
  obtain ⟨v,rfl⟩ := val (graph mg) hy
  exact e.2.1 _ (sub _ (mg.2 _ v).1)

end IU611.Fusion
