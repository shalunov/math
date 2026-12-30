import SharpMarkedHistoryAbsolute
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

noncomputable def sharpMarkedHistoryParameters (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) (A : (extension M g).obj) : Nat → (extension M g).obj :=
  fun n => sharpMarkedCheckedDefParams M g G A (extension M g).empty (extension M g).empty (n+2)

theorem sharp_marked_history_parameters_in (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (gc : sharpLiteralConstructible V B G.data)
    {A : (extension M g).obj} (ac : sharpMarkedGenericImage M g B A) :
    ∀ n, sharpMarkedGenericImage M g B (sharpMarkedHistoryParameters M g G A n) := by
  let j := check M g
  let I := sharpMarkedGenericImage M g B
  let Z := sharp_marked_name_image_ZF M g pc lc
  have read (x : V.obj) (h : x ∈ [G.P,G.C,G.K,G.EL,G.ER,G.ML,G.MR,G.Mark,G.Fl,G.Fr,G.Body]) :
      I (j x) := sharp_marked_ground_point_in_name_image M g pc
    (sharp_literal_constructible_transitive V B _ _ gc ((sharp_list_set_iff V _ _).mpr h))
  intro n
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|n
  · exact read G.C (by simp)
  · exact Z.ordinals _ (extension M g).omega_ord
  · exact Z.zero
  · exact read G.EL (by simp)
  · exact read G.ER (by simp)
  · exact read G.ML (by simp)
  · exact read G.MR (by simp)
  · exact read G.Mark (by simp)
  · exact ac
  · exact read G.Fl (by simp)
  · exact read G.Fr (by simp)
  · exact read G.Body (by simp)
  · exact Z.zero

theorem sharp_marked_new_history_absolute (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (gc : sharpLiteralConstructible V B G.data)
    {A a F : (extension M g).obj} (ac : sharpMarkedGenericImage M g B A)
    (o : (extension M g).Ordinal a) (fc : sharpMarkedGenericImage M g B F) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
      (push F (push a (sharpMarkedHistoryParameters M g G A))) sharpFNewHistory ↔
      relativeHistory (extension M g) (sharpMarkedDefBase (extension M g) A) a F := by
  let E := extension M g
  let I := sharpMarkedGenericImage M g B
  let Z := sharp_marked_name_image_ZF M g pc lc
  let s := push F (push a (sharpMarkedHistoryParameters M g G A))
  have sc := sharp_inner_env_push (sharp_inner_env_push
    (sharp_marked_history_parameters_in M g G pc lc gc ac) (Z.ordinals a o)) fc
  apply sharp_history_absolute Z s sc o
  intro d W i z b y yc zc
  let t := push y (push b (push z (push i (push W (push d s)))))
  have words : t ∘ sharpNewStepIndices 0 2 8 = sharpMarkedCheckedDefParams M g G A y z := by
    funext n
    rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> rfl
  exact (sharp_class_rename E.mem I _ _ _).trans
    (words.symm ▸ sharp_marked_new_base_step_absolute M g G pc lc gc yc ac zc)

end IU13B2.Dyadic.InternalTree.Loom
