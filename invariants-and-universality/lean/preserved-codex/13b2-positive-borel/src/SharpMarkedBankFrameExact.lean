import SharpMarkedBankFrame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}


theorem sharp_checked_bank_inner_frame_exact (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj} (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges) (bC : sharpLiteralConstructible V B G.data)
    {U A : (extension M g).obj} (uc : sharpMarkedGenericImage M g B U)
    (ac : sharpMarkedGenericImage M g B A) :
    ∃ J : SharpTruthFrame (extension M g) U A,
      J.C = check M g G.C ∧ J.EL = check M g G.EL ∧ J.ER = check M g G.ER ∧
      J.ML = check M g G.ML ∧ J.MR = check M g G.MR ∧ J.Mk = check M g G.Mark ∧
      J.Fl = check M g G.Fl ∧ J.Fr = check M g G.Fr ∧ J.Bdy = check M g G.Body ∧
      SharpFrameRootSyntax J ∧
      sharpMarkedGenericImage M g B J.E ∧ sharpMarkedGenericImage M g B J.D ∧
      sharpMarkedGenericImage M g B J.S ∧
      ∀ a, (extension M g).mem a J.E ↔ sharpMarkedGenericImage M g B a ∧
        (extension M g).Map a (extension M g).omega U := by
  let E := extension M g
  let j := check M g
  let I := sharpMarkedGenericImage M g B
  have read (x : V.obj) (h : x ∈ [G.P,G.C,G.K,G.EL,G.ER,G.ML,G.MR,G.Mark,G.Fl,G.Fr,G.Body]) :
      I (j x) := sharp_marked_ground_point_in_name_image M g pc
    (sharp_literal_constructible_transitive V B _ _ bC ((sharp_list_set_iff V _ _).mpr h))
  have tag0 := sharp_checked_bank_atom M g G 0 G.grammar.2.2.1
  have tag1 := sharp_checked_bank_atom M g G 1 G.grammar.2.2.2.1
  have tag2 := sharp_checked_bank_atom M g G 2 G.grammar.2.2.2.2.1
  have tag3 := sharp_checked_bank_atom M g G 3 G.grammar.2.2.2.2.2.1
  have tag4 := sharp_checked_bank_atom M g G 4 G.grammar.2.2.2.2.2.2.1
  have tag5 := sharp_checked_bank_child M g G 5 G.grammar.2.2.2.2.2.2.2.1
  have tag6 := sharp_checked_bank_child M g G 6 G.grammar.2.2.2.2.2.2.2.2.1
  have tag7 := sharp_checked_bank_child M g G 7 G.grammar.2.2.2.2.2.2.2.2.2
  have rk : E.Map (j G.K) (j G.C) E.omega := (sharp_original_map_iff M g _ _ _).mp G.rank
  have lower (c d : E.obj) (cc : E.mem c (j G.C)) (dc : E.mem d (j G.C))
      (ed : E.atPair (j G.Fl) c d ∨ E.atPair (j G.Fr) c d ∨ E.atPair (j G.Body) c d) :
      E.mem (E.app (j G.K) d) (E.app (j G.K) c) := by
    obtain ⟨c₀,ct,rfl⟩ := ((extension_spec M g).1 _ _).mp cc
    obtain ⟨d₀,dt,rfl⟩ := ((extension_spec M g).1 _ _).mp dc
    have ec := map_at rk ((old_edge M g _ _ _).mpr (G.rank.2 _ ct).2)
    have ee := map_at rk ((old_edge M g _ _ _).mpr (G.rank.2 _ dt).2)
    rw [ec,ee]
    apply (sharp_ground_membership M g _ _).mpr
    apply G.lower _ _ ct dt
    rcases ed with h|h|h
    · exact .inl ((old_edge M g _ _ _).mp h)
    · exact .inr (.inl ((old_edge M g _ _ _).mp h))
    · exact .inr (.inr ((old_edge M g _ _ _).mp h))
  obtain ⟨a,b,φ,code⟩ := sharp_marked_name_image_definable M g B
  obtain ⟨J,jC,jEL,jER,jML,jMR,jM,jl,jr,jb,je,jd,js,eenv⟩ :=
    sharp_actual_inner_truth_frame (sharp_marked_name_image_ZF M g pc lc) φ a b code
      uc (read G.C (by simp)) (read G.K (by simp)) (read G.EL (by simp)) (read G.ER (by simp))
      (read G.ML (by simp)) (read G.MR (by simp)) (read G.Mark (by simp)) ac
      (read G.Fl (by simp)) (read G.Fr (by simp)) (read G.Body (by simp)) rk
      (fun _ _ h => (sharp_rel_bound_cross tag7 h).2) lower
  have ji (e k i : E.obj) (h : E.mem (E.ordered (E.ordered e k) i) J.C) : E.mem i E.omega := by
    have h' : E.mem (E.ordered (E.ordered e k) i) (j G.C) := jC ▸ h
    obtain ⟨c,cc,eq⟩ := ((extension_spec M g).1 _ _).mp h'
    obtain ⟨e',k',i',iω,eCode⟩ := G.code_shape cc
    have eCode' : j c = E.ordered (E.ordered (j e') (j k')) (j i') :=
      (congrArg j eCode).trans ((sharp_check_ordered M g _ _).trans
        (congrArg (fun h => E.ordered h (j i')) (sharp_check_ordered M g e' k')))
    obtain ⟨_,rfl⟩ := ordered_inj (M := E) (eCode'.symm.trans eq)
    exact (sharp_ground_membership M g _ _).mpr iω
  have syntaxJ : SharpFrameRootSyntax J := ⟨ji,
    jC.symm ▸ jEL.symm ▸ tag0,jC.symm ▸ jER.symm ▸ tag1,
    jC.symm ▸ jML.symm ▸ tag2,jC.symm ▸ jMR.symm ▸ tag3,
    jC.symm ▸ jM.symm ▸ tag4,jC.symm ▸ jl.symm ▸ tag5,
    jC.symm ▸ jr.symm ▸ tag6,jC.symm ▸ jb.symm ▸ tag7⟩
  exact ⟨J,jC,jEL,jER,jML,jMR,jM,jl,jr,jb,syntaxJ,je,jd,js,eenv⟩

end IU13B2.Dyadic.InternalTree.Loom
