import IU611Separated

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

theorem splitBit (h : M.sub x (M.succ n)) :
    ∃ y, M.sub y n ∧ (x = y ∨ x = adjoin M n y) := by
  obtain ⟨y,k⟩ := separate n (P:=fun i => M.mem i x) (by repeat' foStep)
  refine ⟨_,fun _ v => ((k _).mp v).1,?_⟩
  by_cases a : M.mem n x
  · right
    apply z.ext
    intro i
    rw [adjoinH,k]
    exact ⟨fun m => (succMem.mp (h _ m)).imp (fun t => ⟨t,m⟩) id,
      fun m => m.elim And.right (fun t => t.symm ▸ a)⟩
  left
  exact z.ext _ _ (fun _ => ⟨fun m => (k _).mpr
    ⟨(succMem.mp (h _ m)).resolve_right (fun e => a (e ▸ m)),m⟩,fun m => ((k _).mp m).2⟩)

theorem finiteOD (u : M.obj) (hn : M.mem n M.omega) (sub : M.sub x n) : OD M u u x := by
  suffices ∀ n, M.mem n M.omega → ∀ y, M.sub y n → OD M u u y from this _ hn _ sub
  refine induct (P:=fun n => ∀ y, M.sub y n → OD M u u y) ?_ ?_ ?_
  · apply L.D.unary;unfold OD;repeat' first | apply L.D.relativeOD | foStep
  · intro x k
    obtain rfl := subExt k (fun _ m => False.elim (z.empty_spec _ m))
    exact ordinalOD _ _ (emptyOrdinal M)
  intro n h ih x sub
  obtain ⟨_,e,rfl|rfl⟩ := splitBit sub
  · exact ih _ e
  apply odFromTwo (ih _ e) (ordinalOD u u (natOrdinal h))
    (P:=fun b n y => ∀ i, M.mem i y ↔ M.mem i b ∨ i = n)
  · intro α E B N Y hb hn hy;repeat' pureStep
  exact fun _ => ⟨fun l => z.ext _ _ (fun i => (l i).trans adjoinH.symm),fun e => e.symm ▸
    (fun _ => adjoinH)⟩

theorem finiteInner (ha : M.isTrans a) (hn : M.mem n M.omega) (sub : M.sub x n) : Inner M a x := by
  suffices ∀ n, M.mem n M.omega → ∀ y, M.sub y n → Inner M a y from this _ hn _ sub
  refine induct (P:=fun n => ∀ y, M.sub y n → Inner M a y) ?_ ?_ ?_
  · apply L.D.unary;repeat' first | apply L.D.inner | foStep
  · intro x k
    have e : x = M.empty := subExt k (fun _ m => False.elim (z.empty_spec _ m))
    rw [e]
    exact innerOrdinal ha (emptyOrdinal M)
  intro n h ih x sub
  obtain ⟨_,e,rfl|rfl⟩ := splitBit sub
  · exact ih _ e
  exact innerAdd ha (innerOrdinal ha (natOrdinal h)) (ih _ e)

theorem fullBits (ha : M.isTrans a) {I : (model ha).obj} (hi : (model ha).mem I (model ha).omega) :
    (inc ha).up ((model ha).power I) = M.power ((inc ha).up I) := by
  haveI Z : ZF (model ha) := modelZF ha
  let J := inc ha
  have h : M.mem (J.up I) M.omega := J.omega ▸ J.mem.mpr hi
  apply z.ext
  intro x
  rw [J.members,z.power_spec]
  constructor
  · rintro ⟨_,k,rfl⟩
    exact J.sub.mpr ((Z.power_spec ..).mp k)
  intro s
  let X : (model ha).obj := ⟨x,finiteInner ha h s⟩
  exact ⟨X,(Z.power_spec ..).mpr (J.sub.mp s),rfl⟩

theorem subStep (h : M.sub i (M.succ n)) (e : ¬ M.mem n i) : M.sub i n :=
  fun _ k => (succMem.mp (h _ k)).resolve_right (fun v => e (v ▸ k))

theorem growSub (h : M.sub i n) : M.sub (adjoin M n i) (M.succ n) :=
  fun _ k => succMem.mpr ((adjoinH.mp k).imp_left (h _))

theorem bitBefore (h : M.sub i n) : ¬ M.mem n i := fun e => irreflexive _ (h _ e)

end IU611.Fusion
