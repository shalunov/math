import InternalReadings1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop}
  {x y z : A → ZFSet.{u}} {f : A → ZFSet.{u} → Prop}

theorem existsGround (h : Defin M (More V) (fun w => f w.2 w.1)) :
    Defin M V (fun w => ∃ t ∈ M, f w t) := .ex h

theorem allGround (h : Defin M (More V) (fun w => f w.2 w.1)) :
    Defin M V (fun w => ∀ t ∈ M, f w t) := by
  have k := Defin.neg (existsGround (f := fun w t => ¬f w t) (Defin.neg h))
  simpa using k

theorem implGround {p q : A → Prop} (h : Defin M V p) (k : Defin M V q) :
    Defin M V (fun w => p w → q w) := by
  simpa [imp_iff_not_or] using Defin.disj (Defin.neg h) k

theorem liftConst {t : ZFSet.{u}} (h : V (fun _ => t)) : More V (fun _ => t) :=
  More.old h
theorem liftArg : More (Param M) Prod.snd := More.old Param.arg

variable (B : Ground M l) {X Y Z : ZFSet.{u}}

theorem iffGround {p q : A → Prop} (h : Defin M V p) (k : Defin M V q) :
    Defin M V (fun w => p w ↔ q w) := by
  simpa [iff_iff_implies_and_implies] using Defin.conj (implGround h k) (implGround k h)

macro "internal_def" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact More.new
    | exact liftArg
    | exact Param.arg
    | apply liftConst
    | apply More.old
    | exact (More.old More.new)
    | exact (More.old liftArg)
    | exact (More.old (More.old More.new))
    | exact (More.old (More.old liftArg))
    | exact (More.old (More.old (More.old More.new)))
    | exact (More.old (More.old (More.old liftArg)))
    | exact (More.old (More.old (More.old (More.old More.new))))
    | exact (More.old (More.old (More.old (More.old liftArg))))
    | exact (More.old (More.old (More.old (More.old (More.old More.new)))))
    | exact (More.old (More.old (More.old (More.old (More.old liftArg)))))
    | exact (More.old (More.old (More.old (More.old (More.old (More.old More.new))))))
    | exact (More.old (More.old (More.old (More.old (More.old (More.old liftArg))))))
    | exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new)))))))
    | exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old liftArg)))))))
    | exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new))))))))
    | exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old liftArg))))))))
    | exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old More.new)))))))))
    | exact (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old (More.old liftArg)))))))))
    | apply Param.const
    | apply Defin.conj
    | apply Defin.disj
    | apply existsGround
    | apply allGround
    | apply iffGround
    | apply Defin.neg
    | apply implGround
    | apply Defin.pairIs
    | apply Defin.edge
    | apply Defin.eq
    | apply Defin.mem)

include B

theorem Ground.sep {f : ZFSet.{u} → Prop} (hx : X ∈ M) (h : Defin M (Param M) f) :
    ZFSet.sep f X ∈ M := by
  obtain ⟨Y,hy,k⟩ := cut (emptyOrder B) B.axioms hx h
  exact (ZFSet.ext fun z => (k z).trans mem_sep.symm) ▸ hy

theorem Ground.rel {f : ZFSet.{u} → ZFSet.{u} → Prop} (hx : X ∈ M) (hy : Y ∈ M)
    (h : Defin M (More (More (Param M))) (fun w => f w.2.1 w.1)) : relation X Y f ∈ M := by
  let s := fun z => ∃ x ∈ M, ∃ y ∈ M, x ∈ X ∧ y ∈ Y ∧ z = pair x y ∧ f x y
  have t : Defin M (Param M) s := by
    unfold s
    internal_def
  have e : ZFSet.sep s (prod X Y) = relation X Y f := by
    apply ZFSet.ext
    intro z
    rw [mem_sep,relation,mem_sep]
    exact and_congr_right fun _ =>
      ⟨fun ⟨x,_,y,_,a,b,k⟩ => ⟨x,a,y,b,k⟩,
       fun ⟨x,a,y,b,k⟩ => ⟨x,B.transitive hx a,y,B.transitive hy b,a,b,k⟩⟩
  exact e ▸ B.sep (B.space.prod hx hy) t

theorem Ground.restrictFn {F : ZFSet.{u}} (hx : X ∈ M) (hy : Y ∈ M) (hf : F ∈ M) :
    relation X Y (fun x y => pair x y ∈ F) ∈ M :=
  B.rel hx hy (by internal_def)

theorem Ground.below_sub (hx : X ∈ M) (hy : Y ∈ M) (s : X ⊆ Y) : Below M X Y := by
  let d := relation X Y Eq
  have hd : d ∈ M := B.rel hx hy (by internal_def)
  refine ⟨d,hd,⟨?_,fun x u => ⟨x,rel_mem.mpr ⟨u,s u,rfl⟩,fun _ h => (rel_mem.mp h).2.2.symm⟩⟩,
    fun _ _ _ a b => (rel_mem.mp a).2.2.trans (rel_mem.mp b).2.2.symm⟩
  exact fun _ h => (mem_sep.mp h).1

theorem Ground.compose (hx : X ∈ M) (hz : Z ∈ M)
    (a : Below M X Y) (b : Below M Y Z) : Below M X Z := by
  obtain ⟨f,hf,u⟩ := a
  obtain ⟨g,hg,v⟩ := b
  let R := relation X Z (fun x z => ∃ y ∈ M, pair x y ∈ f ∧ pair y z ∈ g)
  have hr : R ∈ M := B.rel hx hz (by internal_def)
  refine ⟨R,hr,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro x h
    obtain ⟨y,k,_⟩ := u.1.2 _ h
    obtain ⟨z,q,_⟩ := v.1.2 _ (pair_mem_prod.mp (u.1.1 k)).2
    have ym := B.transitive (B.transitive (B.transitive hf k)
      (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))
    refine ⟨z,rel_mem.mpr ⟨h,(pair_mem_prod.mp (v.1.1 q)).2,_,ym,k,q⟩,?_⟩
    intro t ht
    obtain ⟨_,_,y',_,k',q'⟩ := rel_mem.mp ht
    rw [func_single u.1 k' k] at q'
    exact func_single v.1 q' q
  intro x x' z h k
  obtain ⟨_,_,y,_,m,n⟩ := rel_mem.mp h
  obtain ⟨_,_,y',_,m',n'⟩ := rel_mem.mp k
  rw [v.2 _ _ _ n n'] at m
  exact u.2 _ _ _ m m'

end IU1634.Internal
