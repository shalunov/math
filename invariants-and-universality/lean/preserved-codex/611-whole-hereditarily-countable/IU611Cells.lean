import IU611Narrow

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

def NoCells (M : Sets.{u}) [ZF M] (c r u a : M.obj) :=
  ∀ x, M.mem x a ↔ M.mem x c ∧ NoCell M u c r x

theorem cellsExist (hc : Cantor M c) (od : OD M u u r) :
    ∃ a, NoCells M c r u a ∧ OD M u u a := by
  obtain ⟨a,m⟩ := separate c (P:=NoCell M u c r)
    (by unfold NoCell OD;repeat' first | apply L.D.relativeOD | foStep)
  refine ⟨_,m,?_⟩
  apply odFromThree (cantorOD u hc) od (leftOD u u) (P:=NoCells M)
  · intro α Δ C R U A hc hr hu ha
    unfold NoCells NoCell;repeat' first | apply odD | pureStep
  exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (m i).symm),fun e => e.symm ▸ m⟩

theorem allOD (hc : Cantor M c) (u : M.obj) (prod : Product M c c v) :
    EquivalenceOn M c v ∧ OD M u u v := by
  refine ⟨⟨fun _ h => (prod _).mp h,fun _ a => (productPair prod).mpr ⟨a,a⟩,
    fun _ _ a b _ => (productPair prod).mpr ⟨b,a⟩,
    fun _ _ _ a _ b _ _ => (productPair prod).mpr ⟨a,b⟩⟩,?_⟩
  apply odFrom (cantorOD u hc) (P:=fun c v => Product M c c v)
  · intro α Δ C V hc hv;unfold Product;repeat' pureStep
  exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (prod i).symm),fun e => e.symm ▸ prod⟩

theorem cellPanel (a0 : ∀ x, M.mem x a → M.mem x c ∧ NoCell M u c r x) (prod : Product M c c v) (od : OD M u u r)
    (co : Conditions M u a s) (mp : M.mem p s) :
    ∃ b, Panel M c v u p b ∧ OD M u u b ∧ Certifies M r b False := by
  let B := fun p r b => ∀ t, M.mem t b ↔ ∃ x y,
    t = M.ordered x y ∧ M.mem x p ∧ M.mem y p ∧ ¬ M.atPair r x y
  obtain ⟨d,w⟩ := productExists p p
  obtain ⟨b,l⟩ := separate d (P:=fun t => ∃ x y, t = M.ordered x y ∧
    M.mem x p ∧ M.mem y p ∧ ¬ M.atPair r x y) (by repeat' foStep)
  have k : B p r b := fun _ => (l _).trans (and_iff_right_of_imp fun ⟨_,_,e,i,j,_⟩ =>
    (w _).mpr ⟨_,_,i,j,e⟩)
  have sub : M.sub p c := within (fun _ m => (a0 _ m).1) co mp
  have pr {x y} (e : M.atPair b x y) : M.mem x p ∧ M.mem y p ∧ ¬ M.atPair r x y := by
    obtain ⟨_,_,e',m⟩ := (k _).mp e
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e'
    exact m
  refine ⟨b,⟨?_,?_,?_⟩,?_,fun _ _ h => iff_false_intro (pr h).2.2⟩
  · intro t h
    obtain ⟨_,_,e,i,j,_⟩ := (k _).mp h
    exact ⟨_,_,sub _ i,sub _ j,e⟩
  · intro x hx
    obtain ⟨y,m,ne⟩ := (a0 _ (((co _).mp mp).1 _ hx)).2 p ((co _).mp mp).2.2 sub hx
    exact ⟨_,(k _).mpr ⟨_,_,rfl,hx,m,ne⟩⟩
  · intro o x y e
    have d : M.mem x p ∧ M.mem y p := by
      cases o
      · exact ⟨(pr e).1,(pr e).2.1⟩
      exact ⟨(pr (x:=y) (y:=x) e).2.1,(pr (x:=y) (y:=x) e).1⟩
    have a := sub _ d.1
    have b := sub _ d.2
    exact ⟨d.1,d.2,a,b,fun _ l _ => l.2.2 _ _ a b ((productPair prod).mpr ⟨a,b⟩)⟩
  apply odFromTwo ((co _).mp mp).2.2 od (P:=B)
  · intro α Δ P R Y hp hr hy;unfold B;repeat' pureStep
  exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (k i).symm),fun e => e.symm ▸ k⟩

end IU611.Fusion
