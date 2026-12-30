import SharpMarkedHistoryAdvance
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

theorem sharp_marked_whole_history_in (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (gc : sharpLiteralConstructible V B G.data)
    {A a F : (extension M g).obj} (ac : sharpMarkedGenericImage M g B A)
    (oa : (extension M g).Ordinal a)
    (hF : relativeHistory (extension M g) (sharpMarkedDefBase (extension M g) A) a F) :
    sharpMarkedGenericImage M g B F := by
  let E := extension M g
  let I := sharpMarkedGenericImage M g B
  let Step := sharpMarkedDefBase E A
  let Z := sharp_marked_name_image_ZF M g pc lc
  have unique (u x y : E.obj) (hx : Step u x) (hy : Step u y) : x = y := by
    obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique E A u
    exact (one _ hx).trans (one _ hy).symm
  have closed (u x : E.obj) (uc : I u) (xstep : Step u x) : I x :=
    sharp_marked_new_def_step_closed M g G pc lc gc uc ac xstep
  obtain ⟨p,rule⟩ := sharp_true_packed_marked_step E A
  have same : sharpPackedMarkedStepBase E p = Step :=
    funext fun u => funext fun x => propext (rule u x)
  obtain ⟨b0,F0,φ,code⟩ := sharp_marked_name_image_definable M g B
  let r : Nat → Nat := fun
    | 0 => 0 | 1 => 3 | _ => 4
  let env := push p (push b0 (E.env F0))
  have inside (i H : E.obj) :
      (sharpRename r φ).holds E.mem (push H (push i env)) ↔ I H := by
    have e : push H (push i env) ∘ r = push H (push b0 (E.env F0)) := by
      funext n
      rcases n with _|_|n <;> rfl
    exact (sharp_rename E.mem _ _ _).trans (e.symm ▸ code H)
  have d : E.D (fun w => ¬ ∃ H,
      (sharpRename r φ).holds E.mem (push H w) ∧
      relativeHistory E (sharpPackedMarkedStepBase E (w 1)) (w 0) H) := by
    apply D.neg
    apply D.some
    have plain : E.D (fun w =>
      (sharpRename r φ).holds E.mem w ∧
      relativeHistory E (sharpPackedMarkedStepBase E (w 2)) (w 1) (w 0)) :=
      (show E.D (fun w => (sharpRename r φ).holds E.mem w) from ⟨_,fun _ => Iff.rfl⟩).both
        (relative_history_parameter_definable (sharp_packed_marked_step_base_definable E) 2 1 0)
    apply D.congr plain
    intro w
    have eq : push (w 0) (fun i => w (i+1)) = w := by
      funext n
      cases n <;> rfl
    rw [eq]
  obtain ⟨Bad,br⟩ := E.cut (E.succ a) env _ d
  have bad (i : E.obj) : E.mem i Bad ↔ E.mem i (E.succ a) ∧
      ¬ ∃ H, I H ∧ relativeHistory E Step i H := by
    rw [br]
    exact and_congr_right fun _ => not_congr (exists_congr fun H =>
      and_congr (inside i H) (by change relativeHistory E (sharpPackedMarkedStepBase E p) i H ↔ _; rw [same]))
  by_contra fc
  have ab : E.mem a Bad := (bad a).mpr ⟨(E.mem_succ a a).mpr (.inr rfl),
    fun ⟨H,hc,hH⟩ => fc ((sharp_same_relative_history oa unique hH hF) ▸ hc)⟩
  obtain ⟨i,ib,min⟩ := E.laws.foundation Bad (nonempty_set ab)
  obtain ⟨ia,iw⟩ := (bad i).mp ib
  have oi := ord_mem (sharp_succ_ordinal oa) ia
  have old (j : E.obj) (ji : E.mem j i) : ∃ H, I H ∧ relativeHistory E Step j H := by
    by_contra no
    exact min _ ji ((bad j).mpr ⟨(sharp_succ_ordinal oa).1 _ ia _ ji,no⟩)
  obtain ⟨H,hH⟩ := sharp_actual_marked_history_base E A i oi
  have hc := sharp_history_advance Z unique closed (sharpMarkedHistoryParameters M g G A)
    (sharp_marked_history_parameters_in M g G pc lc gc ac)
    (fun b K ob kc => sharp_marked_new_history_absolute M g G pc lc gc ac ob kc) oi hH old
  exact iw ⟨H,hc,hH⟩

theorem sharp_marked_new_constructible_in (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (gc : sharpLiteralConstructible V B G.data)
    {A x : (extension M g).obj} (ac : sharpMarkedGenericImage M g B A)
    (lx : sharpLiteralConstructible (extension M g) A x) :
    sharpMarkedGenericImage M g B x := by
  obtain ⟨a,y,oa,hy,xy⟩ := lx
  obtain ⟨F,hF,row⟩ := hy
  have Z := sharp_marked_name_image_ZF M g pc lc
  have fi := sharp_marked_whole_history_in M g G pc lc gc ac oa hF
  exact Z.transitive _ _ (sharp_inner_graph_fields Z fi row).2 xy

end IU13B2.Dyadic.InternalTree.Loom
