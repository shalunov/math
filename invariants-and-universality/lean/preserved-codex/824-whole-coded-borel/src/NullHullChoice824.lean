import OptSelect824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option maxRecDepth 5300
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed
namespace Brief824.Degree.Hull
open IU8111DC.TreeGame.Challenge.Internal
universe u
variable {M : Model.{u}} (h : ZF M.toSets) {q : M.obj}
variable {Γ : Type u} {A : Ctx M Γ} {k U : Γ → M.obj} {x r : Γ → Real M}

def eligible (M : Model.{u}) (q k U : M.obj) :=
  smallOpen M.toSets U k ∧ ∀ x r : Real M, I M.toSets q (binary x) (binary r) →
    openCover M.toSets U (binary r)

include h
theorem smallD (u : V A k) (v : V A U) :
    D A (fun z => smallOpen M.toSets (U z) (k z)) := by
  let s := fun t => push (U t) (push (k t) (push M.omega fun _ => M.two))
  have e : ∀ i, V A (fun z => s z i) := by
    rintro (_|_|_|i)
    · exact v
    · exact u
    · exact V.const _
    · exact V.const _
  exact (PlayCode.syntaxD (openF 2 3 0 1) s e).congr
    (fun z => open_ok h (s z) 2 3 0 1 rfl rfl)

theorem coverD (u : V A U) (v : RV A r) :
    D A (fun z => openCover M.toSets (U z) (binary (r z))) := by
  let s := fun t => push (U t) (push (binary (r t)) (push M.omega fun _ => M.two))
  have e : ∀ i, V A (fun z => s z i) := by
    rintro (_|_|_|i)
    · exact u
    · exact v.bit.graph
    · exact V.const _
    · exact V.const _
  exact (PlayCode.syntaxD (coversF 2 3 0 1) s e).congr
    (fun z => covers_ok h (s z) 2 3 0 1 rfl rfl (bit_graph_real h _))

theorem membershipD (cq : code M.toSets q) (a : RV A x) (b : RV A r) :
    D A (fun z => I M.toSets q (binary (x z)) (binary (r z))) := by
  obtain ⟨i,t⟩ := Address.index_total h (Indexed.two h).property h.zero_nat
  let j : N M := ⟨i,t.2.2.1⟩
  have d := PlayCode.nodeD h cq (Num.const j) (b.bit.graph.ord a.bit.graph)
  refine d.congr ?_
  intro z
  let p : Plays M := (⟨bit (r z),bitIn _⟩,⟨bit (x z),bitIn _⟩)
  have e := PlayCode.output_node h cq (j:=j) t p
  have eq (y : Real M) : tape (bit y) = y :=
    Real.by_bit fun i => ((bitIn y).bit_tape i).trans (bit_bool _ _)
  dsimp only [p] at e
  rw [eq,eq] at e
  exact e

theorem eligibleD (cq : code M.toSets q) : RelationD M (eligible M q) := by
  intro Γ C k U u v
  apply D.and (smallD h u v)
  apply D.allR
  apply D.allR
  let x := (RV.view (V.last C)).up
  let r := RV.view (V.last C.up)
  exact (membershipD h cq x r).imp (coverD h v.up.up r)

/-- A single internal table of subfamilies of the set of binary words.
The ordinal injection on its power set selects a least cover for each row. -/
theorem cover_rows (z : Relative.choice M.toSets) (cq : code M.toSets q)
    (n : coinNull M.toSets (fun r => ∃ x, real M.toSets x ∧ I M.toSets q x r)) :
    ∃ F Y, M.Map F M.omega Y ∧ ∀ i, nat M.toSets i →
      smallOpen M.toSets (M.app F i) i ∧ ∀ r x, real M.toSets r → real M.toSets x →
        I M.toSets q x r → openCover M.toSets (M.app F i) r := by
  obtain ⟨H,t⟩ := Game.finite_domain h
  obtain ⟨δ,o,L,m,a,_⟩ := z (M.power H)
  have d : RelationD M (eligible M q) := eligibleD h cq
  obtain ⟨F,Y,g,f⟩ := donor_map h (bestD d (M.power H) L (V.root M)) M.omega
  refine ⟨F,Y,g,?_⟩
  intro i ni
  obtain ⟨U,s,e⟩ := n i ni
  obtain ⟨V,b,w,v⟩ := trim_open h t s
  have j : eligible M q i V :=
    ⟨w,fun x r u => v _ (e _ (bit_graph_real h _) ⟨_,bit_graph_real h _,u⟩)⟩
  have y := (choose_mem d o m a ⟨V,b,j⟩).2
  rw [f _ ni]
  refine ⟨y.1,?_⟩
  intro r x rr rx u
  have l := y.2 (streamReal M x) (streamReal M r)
  unfold binary at l
  rw [graph_streamReal (M:=M) h rx,graph_streamReal (M:=M) h rr] at l
  exact l u
end Brief824.Degree.Hull
