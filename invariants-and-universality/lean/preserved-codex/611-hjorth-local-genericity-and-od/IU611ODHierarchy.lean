import IU611ODStacks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

section
variable {E : Frame M α} {A I F G X : α → M.obj}

theorem pureDefined (ha : Var E A) (hx : Var E X) :
    Pure E (fun i => Defined M (A i) (X i)) := by
  unfold Defined Slice
  repeat' first | apply Pure.stacks | apply Pure.derives | apply Pure.pushes | pureStep

theorem pureGrow (ha : Var E A) (hi : Var E I) (hf : Var E F) (hx : Var E X) :
    Pure E (fun i => Grow M (A i) (I i) (F i) (X i)) := by
  unfold Grow
  repeat' first | apply pureDefined | pureStep

theorem pureLevel (ha : Var E A) (hi : Var E I) (hx : Var E X) :
    Pure E (fun i => Level M (A i) (I i) (X i)) := by
  change Pure E (fun x => M.Ordinal (I x) ∧ ∃ f, (GraphOn M f (I x) ∧
    ∀ j, M.mem j (I x) → ∃ g v, GraphOn M g j ∧ M.sub g f ∧ M.atPair f j v ∧
      Grow M (A x) j g v) ∧ Grow M (A x) (I x) f (X x))
  repeat' first | apply pureGrow | apply Pure.graph | pureStep

theorem pureInner (ha : Var E A) (hx : Var E X) :
    Pure E (fun i => Inner M (A i) (X i)) := by
  unfold Inner
  repeat' first | apply pureLevel | pureStep
end

theorem levelOD (oa : OD M u v a) (h : Level M a i b) : OD M u v b :=
  odFromTwo oa (ordinalOD _ _ h.1) (P:=Level M)
    (fun a i b => pureLevel a i b) (fun _ => ⟨fun g => g.unique h,fun e => e.symm ▸ h⟩)

theorem innerOD (oa : OD M u v a) (ha : ∀ y, M.mem y a → OD M u v y)
    (h : Inner M a x) : OD M u v x := by
  apply Classical.byContradiction
  intro ne
  let P := fun i => ∃ b y, Level M a i b ∧ M.mem y b ∧ ¬ OD M u v y
  have d : D (Context.base M) P := by
    unfold P OD;repeat' first | apply D.relativeOD | apply D.level | foStep
  obtain ⟨_,_,k,l⟩ := h
  obtain ⟨_,_,⟨_,_,m,n,q⟩,least⟩ := leastOrd d ⟨_,k.1,_,_,k,l,ne⟩
  apply q
  rcases (m.mem _).mp n with h|⟨j,b,hj,w,t⟩
  · exact ha _ h
  exact definedOD (levelOD oa w)
    (fun _ e => Classical.byContradiction fun g => least j hj ⟨_,_,w,e,g⟩) t

theorem pairOD (h : OD M u v a) (k : OD M u v b) : OD M u v (M.pair a b) := by
  apply odFromTwo h k (P:=fun a b c => ∀ y, M.mem y c ↔ y = a ∨ y = b)
  · intro α E X Y C hx hy hc;repeat' pureStep
  intro c
  exact ⟨fun l => z.ext _ _ (fun i => (l i).trans (z.pair_spec ..).symm),
    fun e => e.symm ▸ z.pair_spec a b⟩

theorem seedOD (hu : Ordinals M u) (hv : Ordinals M v) (k : Seed M u v t) :
    OD M u v t ∧ ∀ i, M.mem i t → OD M u v i := by
  have p := pairOD (leftOD u v) (rightOD u v)
  refine ⟨p.closure k,?_⟩
  intro i hi
  have e := tcUnique k (tcPair (closureTC hu) (closureTC hv))
  rw [e,adjoinH,joinH,closureMem,closureMem] at hi
  rcases hi with ((rfl|l)|(rfl|l))|rfl
  · exact leftOD _ _
  · exact ordinalOD _ _ (lowerOrd hu l)
  · exact rightOD _ _
  · exact ordinalOD _ _ (lowerOrd hv l)
  exact p

theorem localOD {a : Tape M} (hu : Ordinals M u) (s : Seed M u (IU823FO.degree a) t)
    (h : Inner M t x) : OD M u a.v x := by
  obtain ⟨_,w⟩ := tcExists (M.pair u a.v)
  rw [degreeHierarchy hu s w] at h
  obtain ⟨oa,ha⟩ := seedOD hu (tapeOrd a) w
  exact innerOD oa ha h

end IU611.Hjorth
