import IUGregoryActualCanonicalSharedTypedRawShape

open Set Function

namespace InvariantsUniversality.GregoryFragment

/-- A physical syntax row depends on the total number of displayed
variables, not how those variables were split into base parameters
and already opened binders. The atomic argument values and every
actual raw child stay exactly where they were. -/
theorem TypedDirectSetCode.rebase_total_width
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {atom neg binder all base d x : ℕ}
    (typed : TypedDirectSetCode (E:=E) nums atom neg binder all base d x)
    {base' d' : ℕ} (width : base+d=base'+d') :
    TypedDirectSetCode (E:=E) nums atom neg binder all base' d' x := by
  revert base' d'
  induction typed with
  | @atomNode d x k sym e stamp =>
    intro base' d' width
    let castArgs : Fin k→Fin (base'+d') :=
      fun i=>⟨(e i).val,width ▸ (e i).isLt⟩
    exact .atomNode (e:=castArgs)
      (show TypedRawAtomTape (E:=E) nums x atom sym castArgs from stamp)
  | @negNode d x b pair child ih =>
    intro base' d' width
    exact .negNode pair (ih width)
  | @binderNode d x b pair child ih =>
    intro base' d' width
    have next : base+(d+1)=base'+(d'+1) := by
      simpa only [Nat.add_assoc] using congrArg (fun m : ℕ=>m+1) width
    exact .binderNode pair (ih next)
  | @allNode d x c pair children ih =>
    intro base' d' width
    exact .allNode pair (fun z hz=>ih z hz width)

/-- The child of an existential on n old parameters is evaluated on
the same n+1 slots as the original indexed type, not on a transported
or enlarged tuple. -/
theorem TypedDirectSetCode.as_existential_body
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {atom neg binder all n x : ℕ}
    (typed : TypedDirectSetCode (E:=E) nums atom neg binder all (n+1) 0 x) :
    TypedDirectSetCode (E:=E) nums atom neg binder all n 1 x :=
  typed.rebase_total_width (Nat.add_zero (n+1))

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.TypedDirectSetCode.rebase_total_width
#print axioms InvariantsUniversality.GregoryFragment.TypedDirectSetCode.as_existential_body
