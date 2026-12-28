import NativeGreedy1634

/-! Definable ordered pair projections, and images of internally bounded sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {X : Type} {C : V.Ctx X} {a : X → V.obj}
  {x y t u s k A B : V.obj}

def fieldRel (V : ZFCModel.{0}) (b : Bool) (t x : V.obj) : Prop :=
  if b then ∃ y, t = V.ordered y x else ∃ y, t = V.ordered x y

def field (V : ZFCModel.{0}) (b : Bool) (t : V.obj) : V.obj := by
  classical
  exact if h : ∃ x, fieldRel V b t x then h.choose else V.empty

abbrev π₀ (V : ZFCModel.{0}) := field V false
abbrev π₁ (V : ZFCModel.{0}) := field V true

theorem field_read {b} (h : fieldRel V b t x) : field V b t = x := by
  have g : ∃ z, fieldRel V b t z := ⟨x,h⟩
  unfold field
  rw [dite_eq_left g]
  have v := g.choose_spec
  generalize g.choose = w at v ⊢
  cases b
  · change ∃ y, t = V.ordered x y at h
    change ∃ y, t = V.ordered w y at v
    obtain ⟨_,e⟩ := h
    obtain ⟨_,f⟩ := v
    exact (ordered_inj (M:=V) (f.symm.trans e)).1
  · change ∃ y, t = V.ordered y x at h
    change ∃ y, t = V.ordered y w at v
    obtain ⟨_,e⟩ := h
    obtain ⟨_,f⟩ := v
    exact (ordered_inj (M:=V) (f.symm.trans e)).2

@[simp] theorem π₀_pair (V : ZFCModel.{0}) (x y : V.obj) : π₀ V (V.ordered x y) = x :=
  field_read (b:=false) ⟨y,rfl⟩
@[simp] theorem π₁_pair (V : ZFCModel.{0}) (x y : V.obj) : π₁ V (V.ordered x y) = y :=
  field_read (b:=true) ⟨x,rfl⟩

def InternalFn (V : ZFCModel.{0}) (F : V.obj → V.obj) :=
  ∀ {X : Type} {C : V.Ctx X} {a : X → V.obj}, DF C a → DF C (fun x => F (a x))

theorem fieldDF (V : ZFCModel.{0}) (b : Bool) : InternalFn V (field V b) := by
  intro X C a d
  have test {Y : Type} {D : V.Ctx Y} {u v : Y → V.obj} (i : DF D u) (j : DF D v) :
      DP D (fun z => fieldRel V b (u z) (v z)) := by
    cases b
    · exact DP.some (DP.eq i.up (j.up.ordered (DF.here _)))
    · exact DP.some (DP.eq i.up ((DF.here _).ordered j.up))
  apply DF.graph
  have u : DP (bindC C) (fun z => ∃ x, fieldRel V b (a z.1) x) := by
    apply DP.some
    exact test d.up.up (DF.here _)
  apply DP.congr ((test d.up (DF.here _)).either (u.neg.both (DP.eq (DF.here _) (DF.const _ V.empty))))
  rintro ⟨z,y⟩
  change (fieldRel V b (a z) y ∨ (¬∃ u, fieldRel V b (a z) u) ∧ y = V.empty) ↔ y = field V b (a z)
  constructor
  · rintro (h|⟨h,rfl⟩)
    · exact (field_read h).symm
    · simp [field,h]
  · rintro rfl
    by_cases h : ∃ u, fieldRel V b (a z) u
    · unfold field
      rw [dite_eq_left h]
      exact .inl h.choose_spec
    · exact .inr ⟨h,by simp [field,h]⟩

theorem image_sub {F : V.obj → V.obj} (d : InternalFn V F) (A B : V.obj)
    (h : ∀ i, V.mem i A → V.mem (F i) B) :
    ∃ S, (∀ t, V.mem t S ↔ ∃ i, V.mem i A ∧ F i = t) ∧ V.AtMost S A := by
  obtain ⟨S,e⟩ := V.defineSet B (fun t => ∃ i, V.mem i A ∧ F i = t)
    (DP.some ((DP.mem (DF.here _) (DF.const _ A)).both
      (DP.eq (d (DF.here _)) (DF.input _).up)))
  have k (t) : V.mem t S ↔ ∃ i, V.mem i A ∧ F i = t := by
    refine ⟨fun u => ((e _).mp u).2,?_⟩
    rintro ⟨i,m,rfl⟩
    exact (e _).mpr ⟨h _ m,i,m,rfl⟩
  obtain ⟨w,r⟩ := V.defineRel S A (fun t i => F i = t)
    (DP.eq (d (DF.here _)) (DF.here _).up)
  exact ⟨S,k,disjoint_codes r (fun t => (k t).mp) (fun _ _ _ _ _ _ x y => x.symm.trans y)⟩
end
end IU1634.Native
