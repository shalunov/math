import IU4102HiddenKeyTable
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
open IU4101LookupBank IU4101RankLabelledDemands IU4101FirstSuccessorRestriction IU4101FiniteRenderBorel
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000

open IU4101DualSuccessorPlacement IU4101OrderedNumericWords IU4101MixedLookup
namespace Hidden

private theorem succ_eq (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
private theorem zero_ne_succ (a : N M) : (0 : N M) ≠ S a := (sn a).symm
private theorem one_eq (M : Model.{u}) : (1 : N M) = S 0 := rfl
attribute [local simp] sn succ_eq zero_ne_succ one_eq

theorem fields_read (r l a : N M) :
    look (edgeWord r l a) 0 = r ∧
    look (edgeWord r l a) 1 = lo l ∧
    look (edgeWord r l a) (S 1) = hi l ∧
    look (edgeWord r l a) (S (S 1)) = lo a ∧
    look (edgeWord r l a) (S (S (S 1))) = hi a := by
  obtain ⟨x,y,z,u,v⟩ := valid_indices M
  unfold edgeWord
  rw [field_read _ _ _ _ _ x,field_read _ _ _ _ _ y,field_read _ _ _ _ _ z,
    field_read _ _ _ _ _ u,field_read _ _ _ _ _ v]
  simp [fields]

theorem edge_inj {r l a r' l' a' : N M} (e : edgeWord r l a = edgeWord r' l' a') :
    r = r' ∧ l = l' ∧ a = a' := by
  have f := fields_read r l a
  rw [e] at f
  have g := fields_read r' l' a'
  have pair {x y : N M} (u : lo x = lo y) (v : hi x = hi y) : x = y :=
    (IU4101DenseMixed.pair_split x).symm.trans ((by rw [u,v] : cp (lo x) (hi x) = cp (lo y) (hi y)).trans (IU4101DenseMixed.pair_split y))
  exact ⟨f.1.symm.trans g.1,pair (f.2.1.symm.trans g.2.1) (f.2.2.1.symm.trans g.2.2.1),
    pair (f.2.2.2.1.symm.trans g.2.2.2.1) (f.2.2.2.2.symm.trans g.2.2.2.2)⟩

theorem edge_bound (r l a : N M) : hi l ≤ edgeWord r l a ∧ hi a ≤ edgeWord r l a := by
  have f := fields_read r l a
  exact ⟨f.2.2.1 ▸ look_le_self _ _,f.2.2.2.2 ▸ look_le_self _ _⟩

def Requests (l : N M) (f : Fn M) (b : N M) :=
  tab l (fun j => cp (f j) (look b j))

theorem requests_read {l j : N M} {f : Fn M} (df : Inside f) (b : N M) (hj : j < l) :
    pattern (Requests l f b) j = f j ∧ desired (Requests l f b) j = IU823FO.bool (look b j) := by
  have read : look (Requests l f b) j = cp (f j) (look b j) :=
    look_tab (graph_exists ((show Num (base M) (fun t => f (asN M t)) from
      (FnV.fixed df).call (Num.norm (V.root M))).cp ((Num.const b).look (Num.norm (V.root M))))) hj
  simp only [pattern,desired,read,lo_cp,hi_cp,and_self]

theorem schedule {table : Real M} (tab' : HiddenLookup table) {f g : Fn M}
    (df : Inside f) (dg : Inside g) (l u b c base' : N M)
    (loB : ∀ n, base' < n → ∀ i, i < l → n ≤ eval n (f i))
    (hiB : ∀ n, base' < n → ∀ i, i < u → n ≤ eval n (g i))
    (ls : ∀ n, base' < n → ∀ i j, i < l → j < l → eval n (f i) = eval n (f j) → i = j)
    (hs : ∀ n, base' < n → ∀ i j, i < u → j < u → eval n (g i) = eval n (g j) → i = j)
    (mix : ∀ n i j, i < l → j < u → eval n (f i) ≠ eval n (g j)) :
    ∃ n, base' < n ∧
      (∀ i, i < l → bit table (eval n (f i)) = IU823FO.bool (look b i)) ∧
      ∀ j, j < u → bit table (eval n (g j)) = IU823FO.bool (look c j) := by
  let a := Requests l f b
  let d := Requests u g c
  let w := append a d
  have len : lo w = plus (lo a) (lo d) := append_length _ _
  have al : lo a = l := lo_tab _ _
  have dl : lo d = u := lo_tab _ _
  have parts (i : N M) (h : i < lo w) := append_index_cases (lo a) (lo d) i (len ▸ h)
  have left (i : N M) (h : i < lo a) : pattern w i = f i :=
    (append_pattern_left a d h).trans (requests_read df b (al ▸ h)).1
  have right (i : N M) (h : i < lo d) : pattern w (plus (lo a) i) = g i :=
    (append_pattern_right a d h).trans (requests_read dg c (dl ▸ h)).1
  have law (n : N M) (hn : base' < n) : Valid 1 w n := by
    simp only [Valid,atIndex,nz,ite_false]
    constructor
    · intro i hi
      rcases parts i hi with l'|⟨j,hj,rfl⟩
      · rw [left _ l']
        exact loB n hn _ (al ▸ l')
      rw [right _ hj]
      exact hiB n hn _ (dl ▸ hj)
    intro i j hi hj e
    rcases parts i hi with il|⟨k,ku,rfl⟩ <;> rcases parts j hj with jl|⟨r,ru,rfl⟩
    · rw [left _ il,left _ jl] at e
      exact ls n hn i j (al ▸ il) (al ▸ jl) e
    · rw [left _ il,right _ ru] at e
      exact (mix n i r (al ▸ il) (dl ▸ ru) e).elim
    · rw [right _ ku,left _ jl] at e
      exact (mix n j k (al ▸ jl) (dl ▸ ku) e.symm).elim
    rw [right _ ku,right _ ru] at e
    exact congrArg (plus (lo a)) (hs n hn k r (dl ▸ ku) (dl ▸ ru) e)
  obtain ⟨n,big,_,out⟩ := tab' w base' base' law
  refine ⟨n,big,?_,?_⟩
  · intro i hi
    have t : i < lo a := al.symm ▸ hi
    have e := out i (tll t (append_left a d).1)
    rw [left i t,show desired w i = desired a i from
      congrArg (fun z => IU823FO.bool (IU823FO.hi z)) ((append_left a d).2 i t)] at e
    exact e.trans (requests_read df b hi).2
  intro j hj
  have t : j < lo d := dl.symm ▸ hj
  have hw : plus (lo a) j < lo w := len.symm ▸ plus_strict_right _ t
  have e := out _ hw
  rw [right j t,show desired w (plus (lo a) j) = desired d j from
    congrArg (fun z => IU823FO.bool (hi z)) (append_read_right a d t)] at e
  exact e.trans (requests_read dg c hj).2

end Hidden

#print axioms Hidden.edge_inj
#print axioms Hidden.edge_bound
#print axioms Hidden.schedule
end IU4102PreparedSplit
