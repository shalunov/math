import SharpActualEMPairedPoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ σ τ i a W U g j C E S : V.obj} {J : V.obj → Prop}

/-- The assignment itself can be reused. Its first two entries
are fixed, and every other entry is an ordinal below a. -/
theorem sharp_actual_em_point_retarget
    (assn : sharpEMPointAssignment V B γ U i g)
    (height : ∀ x, V.Ordinal x → (V.mem x U ↔ V.mem x a))
    (bw : V.mem B W) (gw : V.mem γ W) (aw : V.sub a W) :
    sharpEMPointAssignment V B γ W i g := by
  refine ⟨⟨assn.1.1,fun n nw => ⟨?_,(assn.1.2 _ nw).2⟩⟩,assn.2⟩
  by_cases h : V.mem n (sharpTag V 2)
  · rcases (V.mem_succ _ _).mp h with hn|rfl
    · have eq : n = V.empty := ((V.mem_succ _ _).mp hn).resolve_left (V.laws.empty_spec n)
      subst n
      rw [map_at assn.1 assn.2.1]
      exact bw
    · rw [map_at assn.1 assn.2.2.1]
      exact gw
  · have pair := assn.1.2 _ nw
    exact aw _ ((height _ (assn.2.2.2.2.1 _ _ nw h pair.2).1).mp pair.1)

/-- The image cut is paired with the genuine canonical marked cap
of the same height using the very same assignment g. -/
theorem sharp_actual_em_paired_original (og : V.Ordinal γ) (bg : V.sub B γ)
    (oa : V.Ordinal a) (ga : V.mem γ a)
    (cut : imageCut V (sharpLiteralConstructible V B) (fun z => z = B) a U)
    (frame : sharpEMTicketFrame V B U C E S)
    (assn : sharpEMPointAssignment V B γ U i g) (h : typeTruth V C S g τ) :
    ∃ W σ, sharpEMPairedRows V B γ σ τ i a W U g := by
  obtain ⟨W,level,_,bw,aw,_⟩ := sharp_actual_em_history_level bg oa ga
  obtain ⟨O,D,F,T,f,_⟩ := sharp_actual_em_cut_frame oa level
  obtain ⟨σ,ty⟩ := actual_type_section V D T g
  have keep := sharp_actual_em_point_retarget assn cut.2.2.1 bw (aw _ ga) aw
  exact ⟨W,σ,og,bg,⟨O,D,F,T,f,keep,ty⟩,⟨cut.1,cut.2.1 _ rfl,cut.2.2.1,cut.2.2.2.1⟩,
    C,E,S,frame,assn,h⟩

/-- Across every two realizations of the same paired type the two
literal satisfaction rows agree component by component, including on
nonstandard codes. This does not identify the two components. -/
theorem sharp_actual_em_paired_literal {r a' W' U' g' : V.obj}
    (left : sharpEMPairedRows V B γ σ τ i a W U g)
    (right : sharpEMPairedRows V B γ σ τ r a' W' U' g') :
    ∃ C₀ C₁ E₀ E₁ S₀ S₁ D₀ D₁ F₀ F₁ T₀ T₁,
      sharpEMTicketFrame V B W C₀ E₀ S₀ ∧ sharpEMTicketFrame V B W' C₁ E₁ S₁ ∧
      sharpEMTicketFrame V B U D₀ F₀ T₀ ∧ sharpEMTicketFrame V B U' D₁ F₁ T₁ ∧
      ∀ c, (V.mem c C₀ ∧ V.atPair S₀ c g ↔ V.mem c C₁ ∧ V.atPair S₁ c g') ∧
        (V.mem c D₀ ∧ V.atPair T₀ c g ↔ V.mem c D₁ ∧ V.atPair T₁ c g') := by
  obtain ⟨_,_,⟨_,_,_,_,f,_,t⟩,_,_,_,_,e,_,s⟩ := left
  obtain ⟨_,_,⟨_,_,_,_,f',_,t'⟩,_,_,_,_,e',_,s'⟩ := right
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,f.2,f'.2,e,e',fun c =>
    ⟨(t c).symm.trans (t' c),(s c).symm.trans (s' c)⟩⟩

theorem sharp_actual_em_paired_readings {r a' W' U' g' : V.obj}
    (left : sharpEMPairedRows V B γ σ τ i a W U g)
    (right : sharpEMPairedRows V B γ σ τ r a' W' U' g') (p : Formula) :
    (sharpClassSat V.mem (fun z => V.mem z W) (sharpExternalEnv V g) p ↔
      sharpClassSat V.mem (fun z => V.mem z W') (sharpExternalEnv V g') p) ∧
    (sharpClassSat V.mem (fun z => V.mem z U) (sharpExternalEnv V g) p ↔
      sharpClassSat V.mem (fun z => V.mem z U') (sharpExternalEnv V g') p) := by
  obtain ⟨_,_,⟨_,_,_,_,f,q,t⟩,_,_,_,_,e,h,s⟩ := left
  obtain ⟨_,_,⟨_,_,_,_,f',q',t'⟩,_,_,_,_,e',h',s'⟩ := right
  obtain ⟨_,read⟩ := sharp_actual_em_shared_type V p
  exact ⟨(read _ _ _ _ _ _ _ f.2 q.1 t).symm.trans (read _ _ _ _ _ _ _ f'.2 q'.1 t'),
    (read _ _ _ _ _ _ _ e h.1 s).symm.trans (read _ _ _ _ _ _ _ e' h'.1 s')⟩

/-- Every second-component reading of the paired type gives the
entire external indiscernibility scheme above the reference point. -/
theorem sharp_actual_em_paired_tail {r a' W' U' g' : V.obj}
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ)
    (jj : J j) (cut : imageCut V (sharpLiteralConstructible V B) (fun z => z = B) a U)
    (seq : ∃ s, sharpEMSequence V J j s ∧ sharpExternalEnv V g = push B (push γ s))
    (left : sharpEMPairedRows V B γ σ τ i a W U g)
    (right : sharpEMPairedRows V B γ σ τ r a' W' U' g')
    (t : Nat → V.obj) (later' : sharpEMSequence V J j t) (p : Formula) :
    sharpClassSat V.mem (fun z => V.mem z U') (sharpExternalEnv V g') p ↔
      sharpClassSat V.mem (sharpLiteralConstructible V B) (push B (push γ t)) p := by
  obtain ⟨s,ss,env⟩ := seq
  refine (sharp_actual_em_paired_readings left right p).2.symm.trans ?_
  obtain ⟨_,_,_,_,assn,_⟩ := left.2.2.2.2
  have inside (n : Nat) : V.mem (sharpExternalEnv V g n) U :=
    (assn.1.2 _ (emCompiler_sharp_tag_natural V n)).1
  refine (cut.2.2.2.2 _ inside p).trans ?_
  rw [env]
  exact sharp_actual_em_sequence_good tail.good jj (tail.ord _ jj).2 ss later' p
end IU13B2.Dyadic.InternalTree.Loom
