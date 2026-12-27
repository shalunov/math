import F323Native
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


variable {T u O F : M.obj}

/-- On the very same CE321 copy, for every actual internal arity.
O is the set of ordered indices. Each other map acts on unordered sets. -/
theorem fiber_sizes_3_2_3 (c : Copy M e) (h : Forward M T u (mixedMaps M T u O F) e)
    (ht : M.mem t T) (y : M.obj) :
    IU323.Printed M (pullback M (ordered M O t) (ar M u t).v e (read M F t) y) ∧
    IU323.Printed M (imageFiber M (ordered M O t) (ar M u t).v e (read M F t) y) := by
  obtain ⟨K,k⟩ := classifier h ht
  have p := casesOn k (ordered M O t) y
  rw [image_eq c,pull_eq c ht]
  exact ⟨IU323.toPrinted p,IU323.toPrinted (levelImage c p)⟩

def AllFibers (M : Model.{u}) (T u O F e : M.obj) :=
  ∀ t, M.mem t T → ∀ y,
    IU323.Printed M (pullback M (ordered M O t) (ar M u t).v e (read M F t) y) ∧
    IU323.Printed M (imageFiber M (ordered M O t) (ar M u t).v e (read M F t) y)

theorem sameCopy (c : Copy M e) (h : Forward M T u (mixedMaps M T u O F) e) :
    AllFibers M T u O F e := fun _ ht => fiber_sizes_3_2_3 c h ht

/-- Keep the full original mixed classification, converse and finite rule
bounds on the same copy. The copy is supplied by the prior CE321 conclusion. -/
theorem from321 (source : Conclusion M) {r : M.obj} (h : Well M T r) (u O F : M.obj) :
    ∃ e, Copy M e ∧ Forward M T u (mixedMaps M T u O F) e ∧ Converse M T u e ∧
      FiniteRules M T u (mixedMaps M T u O F) e ∧ AllFibers M T u O F e := by
  obtain ⟨e,c,q,d,s⟩ := source T r h u (mixedMaps M T u O F)
  exact ⟨e,c,q,d,s,sameCopy c q⟩

theorem fromProjection (p : OrdinalProjection M) {r : M.obj} (h : Well M T r) (u O F : M.obj) :
    ∃ e, Copy M e ∧ Forward M T u (mixedMaps M T u O F) e ∧ Converse M T u e ∧
      FiniteRules M T u (mixedMaps M T u O F) e ∧ AllFibers M T u O F e := by
  obtain ⟨e,c,l⟩ := common_copy p h u (mixedMaps M T u O F)
  obtain ⟨q,d,s⟩ := from_coherent c l
  exact ⟨e,c,q,d,s,sameCopy c q⟩

theorem fromOrdinalOwner (owner : AD M → OrdinalProjection M) (ad : AD M)
    {r : M.obj} (h : Well M T r) (u O F : M.obj) :
    ∃ e, Copy M e ∧ AllFibers M T u O F e := by
  obtain ⟨e,c,_,_,_,p⟩ := from321 (eqcanon_internal_of_ordinal_projection M owner ad) h u O F
  exact ⟨e,c,p⟩

theorem dpull (o : Bool) (p : V A f) (q : V A g) (r : V A h) (s : V A k) :
    V A (fun x => pullback M o (f x) (g x) (h x) (k x)) := by
  unfold pullback liftTuple IU323.C; nativeFO

theorem dimage (o : Bool) (p : V A f) (q : V A g) (r : V A h) (s : V A k) :
    V A (fun x => imageFiber M o (f x) (g x) (h x) (k x)) := by
  unfold imageFiber OnCopy Listed; nativeFO

theorem levelGraphs (Y n e L : M.obj) (o : Bool) :
    (∃ s, IU323.GraphOn M Y (pullback M o n e L) s) ∧
    (∃ s, IU323.GraphOn M Y (imageFiber M o n e L) s) :=
  ⟨IU323.graph Y (dpull o (V.const _) (V.const _) (V.const _) (V.root _)),
   IU323.graph Y (dimage o (V.const _) (V.const _) (V.const _) (V.root _))⟩

theorem dAll (T u O F : M.obj) (q : V A f) :
    D A (fun x => AllFibers M T u O F (f x)) := by
  let H := fun o t e y =>
    IU323.Printed M (pullback M o (ar M u t).v e (read M F t) y) ∧
    IU323.Printed M (imageFiber M o (ar M u t).v e (read M F t) y)
  have d (o : Bool) : D A.up.up (fun x => H o x.1.2 (f x.1.1) x.2) := by
    have a : V A.up.up (fun x => (ar M u x.1.2).v) := by unfold ar; qo
    have b := (V.const F).rd (V.last A).up
    exact (IU323.dPrinted (dpull o a q.up.up b (V.last _))).and
      (IU323.dPrinted (dimage o a q.up.up b (V.last _)))
  unfold AllFibers
  apply D.all; apply D.imp (by qo); apply D.all
  have r := ((V.last A).up.mem (V.const O))
  have t := (r.imp (d true)).and (r.neg.imp (d false))
  apply D.congr t
  intro x; unfold H ordered
  by_cases s : M.mem x.1.2 O <;> simp [s]

/-- The whole roster property is expressible in the actual membership
language with parameters and the copy as its free argument. -/
theorem formulaAll (T u O F : M.obj) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ e,
      φ.holds M.mem (push e s) ↔ AllFibers M T u O F e := by
  obtain ⟨l,h,d⟩ := dAll T u O F (V.root M)
  obtain ⟨s,hs⟩ := extract l h
  obtain ⟨φ,k⟩ := d id (fun i x => push x s i) hs
  exact ⟨φ,s,k⟩

end Fiber323
