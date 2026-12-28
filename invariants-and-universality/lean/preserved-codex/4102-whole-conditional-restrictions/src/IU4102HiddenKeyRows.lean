import IU4102HiddenKeyWitness
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage
open IU4101DualSuccessorPlacement IU4101RankLabelledDemands IU4101FirstSuccessorRestriction IU4101FiniteRenderBorel
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000

open IU4101OrderedNumericWords IU4101MixedLookup IU4101LowerFamilyPlacement
namespace Hidden

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}
variable {a b u z j : N M}

theorem position_inj {P : N M → Prop} (dp : TestCode P) (b : N M)
    (hm : m < lo (positions P b)) (hn : n < lo (positions P b))
    (eq : look (positions P b) m = look (positions P b) n) : m = n := by
  have inc := increasing_positions dp b
  rcases IU823FO.total m n with (e|lt)|lt
  · exact e
  · exact (ne_of_lt (inc _ _ lt hn) eq).elim
  exact (ne_of_lt (inc _ _ lt hm) eq.symm).elim

theorem key_list (u W names' : N M)
    (some : ∃ a, a < lo names' ∧ ¬ M.mem (symbolAt s.P s.B s.C s.E d u (look names' a)) H) :
    ∃ v, 0 < lo v ∧ Distinct s.P s.B s.C s.E d u v ∧
      (∀ j, j < lo v → ¬ M.mem (keyAt s.P s.B s.C s.E d u (look v j)) H ∧
        hi (hi (look v j)) = W) ∧
      ∀ a, a < lo names' → ¬ M.mem (symbolAt s.P s.B s.C s.E d u (look names' a)) H →
        ∃ j, j < lo v ∧ keyAt s.P s.B s.C s.E d u (look v j) =
          symbolAt s.P s.B s.C s.E d u (look names' a) := by
  let r := IU4101ChosenKeyRoster.triples s.P s.B s.C s.E d u names'
  let P := fun j => ¬ M.mem (keyAt s.P s.B s.C s.E d u (look r j)) H
  have dp : TestCode P := fun j => ((symbol_at_code s.P s.B s.C s.E (V.const d)
    (Num.const u) ((Num.const r).look j).lo).mem (V.const H)).neg
  let y := positions P (lo r)
  let f := fun j => cp (lo (look r (look y j))) (cp 0 W)
  have ok : Inside f := graph_exists
    ((((Num.const r).look ((Num.const y).look (Num.norm (V.root M)))).lo).cp (Num.const _))
  let v := tab (lo y) f
  have len : lo v = lo y := lo_tab _ _
  obtain ⟨dist,_,get⟩ := IU4101ChosenKeyRoster.triples_spec s.P s.B s.C s.E d u names'
  have atJ (j : N M) (hj : j < lo v) :
      look y j < lo r ∧ P (look y j) ∧
      keyAt s.P s.B s.C s.E d u (look v j) = keyAt s.P s.B s.C s.E d u (look r (look y j)) ∧
      hi (hi (look v j)) = W := by
    obtain ⟨l,hp⟩ := (member_positions dp (lo r) _).mp ⟨j,len ▸ hj,rfl⟩
    refine ⟨l,hp,?_⟩
    simp only [v,look_tab ok (len ▸ hj),f,keyAt,lo_cp,hi_cp,and_self]
  have covers (a : N M) (ha : a < lo names')
      (priv : ¬ M.mem (symbolAt s.P s.B s.C s.E d u (look names' a)) H) :
      ∃ j, j < lo v ∧ keyAt s.P s.B s.C s.E d u (look v j) =
        symbolAt s.P s.B s.C s.E d u (look names' a) := by
    obtain ⟨i,hi',eq⟩ := get a ha
    change keyAt s.P s.B s.C s.E d u (look r i) = symbolAt s.P s.B s.C s.E d u (look names' a) at eq
    have p : P i := fun bad => priv (eq ▸ bad)
    obtain ⟨j,jl,e⟩ := (member_positions dp (lo r) i).mpr ⟨hi',p⟩
    have small : j < lo v := len.symm ▸ jl
    refine ⟨j,small,(atJ j small).2.2.1.trans ?_⟩
    change look y j = i at e
    rw [e]
    exact eq
  obtain ⟨a,ha,p⟩ := some
  obtain ⟨j,jl,_⟩ := covers a ha p
  refine ⟨v,llt (zle _) jl,?_,?_,covers⟩
  · intro i j il jl ne eq
    rw [(atJ i il).2.2.1,(atJ j jl).2.2.1] at eq
    exact dist _ _ (atJ i il).1 (atJ j jl).1
      (fun e => ne (position_inj dp (lo r) (len ▸ il) (len ▸ jl) e)) eq
  intro i il
  rw [(atJ i il).2.2.1]
  exact ⟨(atJ i il).2.1,(atJ i il).2.2.2⟩

def Needs (s : Setting M) (d : M.obj) (u v U : N M) :=
  ∃ j, j < lo v ∧ IU4101RecordKeyFilter.Seen s.P s.B s.C s.E d u U v j

theorem key_roster (priv : ∃ x, M.mem x (alphabet (bookOf s h) d k) ∧ ¬ M.mem x H)
    (low W : N M)
    (off : ∀ m, m < lo low → ¬ Over s H d k (hi (term (bookOf s h) d k (look low m)))) :
    let r := rankIndex s.P k
    ∃ v, 0 < lo v ∧ Distinct s.P s.B s.C s.E d r v ∧
      (∀ j, j < lo v → ¬ M.mem (keyAt s.P s.B s.C s.E d r (look v j)) H ∧
        hi (hi (look v j)) = W) ∧
      ∀ m, m < lo low → Needs s d r v (hi (term (bookOf s h) d k (look low m))) := by
  intro r
  by_cases any : ∃ m, m < lo low
  · let f := fun m => term (bookOf s h) d k (look low m)
    have inside : Inside f := graph_exists
      (prepared_term_code s h d k ((Num.const low).look (Num.norm (V.root M))))
    let w := tab (lo low) f
    let t := names w (lo low)
    have found (m : N M) (hm : m < lo low) :
        ∃ j a, j < lo (hi (f m)) ∧ a < lo t ∧ look t a = look (hi (f m)) j ∧
          ¬ M.mem (symbolAt s.P s.B s.C s.E d r (look t a)) H := by
      apply Classical.byContradiction
      intro no
      apply off m hm
      intro j hj
      have e : word w m = hi (f m) := congrArg hi (look_tab inside hm)
      obtain ⟨a,al,eq⟩ := covers_names w (lo low) m j hm (show j < lo (word w m) by rw [e]; exact hj)
      rw [e] at eq
      exact Classical.byContradiction fun bad => no ⟨j,a,hj,al,eq,by rwa [eq]⟩
    obtain ⟨m,hm⟩ := any
    obtain ⟨_,a,_,hl,_,p⟩ := found m hm
    obtain ⟨v,len,dist,on,cover⟩ := key_list s r W t (H:=H) (d:=d) ⟨a,hl,p⟩
    refine ⟨v,len,dist,on,?_⟩
    intro l hl
    obtain ⟨j,a,jl,al,eq,p⟩ := found l hl
    obtain ⟨z,zl,key⟩ := cover a al p
    rw [eq] at key
    exact ⟨z,zl,j,jl,key⟩
  obtain ⟨x,hx,pr⟩ := priv
  obtain ⟨l,rfl⟩ := (alphabet_members _ _ _ _ _ _ _).mp hx
  let t := snoc (emptyNum M) l
  obtain ⟨v,len,dist,on,_⟩ := key_list s r W t (H:=H) (d:=d)
    ⟨lo (emptyNum M),by rw [snoc_len]; exact next _,by rw [snoc_read_last]; exact pr⟩
  exact ⟨v,len,dist,on,fun m hm => (any ⟨m,hm⟩).elim⟩

end Hidden
#print axioms Hidden.key_list
#print axioms Hidden.key_roster
end IU4102PreparedSplit
