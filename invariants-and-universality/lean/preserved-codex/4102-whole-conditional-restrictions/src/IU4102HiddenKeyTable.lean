import IU4102HiddenKeyTemplate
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

namespace Hidden

/-- One enumeration serves the ordinary affine requests and the
variable numerals nested in restriction and label rows. -/
def mode (m : N M) := lo (hi (hi m))
def rows (m : N M) := hi (hi (hi m))
def Fits (m b n : N M) :=
  lo n = lo m ∧ b < n ∧ lo (hi m) < n ∧ Valid (mode m) (rows m) n

theorem fits_code {m b n : Γ → N M} (dm : Num A m) (db : Num A b) (dn : Num A n) :
    D A (fun t => Fits (m t) (b t) (n t)) :=
  (dn.lo.eq dm.lo).and ((db.lt dn).and ((dm.hi.lo.lt dn).and
    (valid_code dm.hi.hi.lo dm.hi.hi.hi dn)))

def chooseAt (m b : N M) := pick 0 (Machine.Smallest (Fits m b))

theorem choose_code {m b : Γ → N M} (dm : Num A m) (db : Num A b) :
    Num A (fun t => chooseAt (m t) (b t)) := by
  unfold chooseAt Machine.Smallest
  apply Num.pick
  let j := Num.norm (V.last A)
  apply D.and (fits_code dm.up db.up j)
  apply D.allN
  let k := Num.norm (V.last A.up)
  exact (k.lt j.up).imp (fits_code dm.up.up db.up.up k).neg

def issued (m b : N M) := atIndex (mode m) (rows m) (chooseAt m b)
def advance (m b : N M) := cp b (stack (issued m b) (lo (rows m)))
def frontier (m : N M) := iter 0 advance m

theorem issued_code {m b j : Γ → N M} (dm : Num A m) (db : Num A b) (dj : Num A j) :
    Num A (fun t => issued (m t) (b t) (j t)) :=
  at_code dm.hi.hi.lo dm.hi.hi.hi (choose_code dm db) dj

theorem advance_code : Step (advance (M:=M)) := by
  intro Γ A m b dm db
  have g := (dm.hi.hi.hi.lo.tab (show FnV A (fun t => issued (m t) (b t)) from
    issued_code dm.up db.up (Num.norm (V.last A)))).hi
  simp only [tab,hi_cp] at g
  exact db.cp g

theorem frontier_code {m : Γ → N M} (dm : Num A m) :
    Num A (fun t => frontier (m t)) :=
  Num.iter (Num.const 0) dm (advance_code (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem next_frontier (m : N M) : frontier (S m) = advance m (frontier m) :=
  iter_succ _ advance_code _

theorem monotone {i m : N M} (h : i ≤ m) : frontier i ≤ frontier m := by
  apply D.ind (r:=fun m => i ≤ m → frontier i ≤ frontier m) _ _ _ m h
  · let z := Num.norm (V.root M)
    let g := frontier_code z
    exact (((Num.const i).eq z).or ((Num.const i).lt z)).imp
      (((Num.const (frontier i)).eq g).or ((Num.const (frontier i)).lt g))
  · rintro (rfl|l)
    · exact IU823FO.refl _
    · exact (lt0 _ l).elim
  · intro k ih e
    rcases e with rfl|l
    · exact IU823FO.refl _
    rw [next_frontier]
    exact ll (ih (ltS.mp l)) (cpL _ _)

def Records (r m j : N M) :=
  Fits m (frontier m) (chooseAt m (frontier m)) ∧ j < lo (rows m) ∧
  issued m (frontier m) j = r

theorem unique {r m j u k : N M} (a : Records r m j) (b : Records r u k) :
    m = u ∧ j = k := by
  have prior {m j u k : N M} (am : Records r m j) (bu : Records r u k) (h : m < u) : False := by
    have low : frontier u < r := by
      rw [← bu.2.2]
      exact tll bu.1.2.1 (bu.1.2.2.2.1 _ bu.2.1)
    have high : r ≤ frontier (S m) := by
      rw [← am.2.2,next_frontier]
      exact ll (stack_traces_bound (f:=issued m (frontier m))
        (graph_exists (issued_code (Num.const m) (Num.const _) (Num.norm (V.root M)))) am.2.1)
        (cpR _ _)
    exact nlt (ll high (monotone (Sle.mpr h))) low
  have e : m = u := by
    rcases IU823FO.total m u with (eq|h)|h
    · exact eq
    · exact (prior a b h).elim
    exact (prior b a h).elim
  subst u
  exact ⟨rfl,a.1.2.2.2.2 _ _ a.2.1 b.2.1 (a.2.2.trans b.2.2.symm)⟩

def OneAt (r : N M) := ∃ m j, Records r m j ∧ desired (rows m) j = 1
def response (r : N M) := if OneAt r then (1 : N M) else 0

theorem inside_response (M : Model.{u}) : Inside (@response M) := by
  have code : D (base M) (fun x => OneAt (asN M x)) := by
    apply D.exN
    apply D.exN
    let m := (Num.norm (V.last (base M))).up
    let j := Num.norm (V.last (base M).up)
    let r := (Num.norm (V.root M)).up.up
    let b := frontier_code m
    let w := m.hi.hi.hi
    exact ((fits_code m b (choose_code m b)).and
      ((j.lt w.lo).and ((issued_code m b j).eq r))).and (((w.look j).hi.bool).eq (Num.const 1))
  exact graph_exists (Num.cond code (Num.const 1) (Num.const 0))

theorem serves {r m j : N M} (a : Records r m j) :
    bit (tape response) r = desired (rows m) j := by
  rw [(inside_response M).bit_tape]
  by_cases d : desired (rows m) j = 1
  · simp only [response,ite_eq_left (show OneAt r from ⟨m,j,a,d⟩),d,IU823FO.bool,nz,ite_false]
  have no : ¬ OneAt r := by
    rintro ⟨u,k,rec',yes⟩
    obtain ⟨rfl,rfl⟩ := unique a rec'
    exact d yes
  unfold response
  rw [ite_eq_right no]
  unfold desired IU823FO.bool at d ⊢
  by_cases z : hi (look (rows m) j) = 0
  · simp only [ite_true,z]
  exact (d (ite_eq_right z)).elim

theorem service (p w part b l : N M) (law : ∀ n : N M, l < n → Valid p w n) :
    ∃ n : N M, lo n = part ∧ b < n ∧
      ∀ j : N M, j < lo w → bit (tape response) (atIndex p w n j) = desired w j := by
  let m := cp part (cp b (cp p w))
  let f := frontier m
  have part' : lo m = part := lo_cp _ _
  have bound : lo (hi m) = b := by simp only [m,hi_cp,lo_cp]
  have mode' : mode m = p := by simp only [m,mode,hi_cp,lo_cp]
  have word : rows m = w := by simp only [m,rows,hi_cp]
  have ok : ∃ n, Fits m f n := by
    let v := cp f (cp b l)
    let n := cp part (S v)
    have h : v < n := tll (next _) (cpR _ _)
    unfold Fits
    rw [part',bound,mode',word]
    exact ⟨n,lo_cp _ _,llt (cpL _ _) h,llt (ll (cpL _ _) (cpR _ _)) h,
      law n (llt (ll (cpR _ _) (cpR _ _)) h)⟩
  obtain ⟨n,g⟩ := Machine.least
    (fits_code (Num.const m) (Num.const f) (Num.norm (V.root M))) ok
  have chosen : chooseAt m f = n := pick_spec g (fun _ e => Machine.Smallest.eq e g)
  refine ⟨n,g.1.1.trans part',bound ▸ g.1.2.2.1,fun j hj => ?_⟩
  have rec' : Records (atIndex p w n j) m j :=
    ⟨chosen.symm ▸ g.1,word.symm ▸ hj,by unfold issued; rw [mode',word,chosen]⟩
  exact (serves rec').trans (by rw [word])

end Hidden

theorem hidden_table (M : Model.{u}) :
    ∃ r : Real M, IU4101DualSuccessorPlacement.UniformLookup r ∧ HiddenLookup r := by
  refine ⟨tape Hidden.response,?_,?_⟩
  · intro w p b var dist
    obtain ⟨_,l,sep⟩ := IU4101LookupSeparation.lawful_from_visible_distinctions w var dist
    obtain ⟨n,pn,bn,ok⟩ := Hidden.service 0 w p b l
      (fun n large => ⟨fun j hj => by
        rw [Hidden.atIndex,ite_eq_left rfl]; exact index_large (var _ hj) _,by
        simpa only [Hidden.atIndex,ite_true,Separates] using sep n large⟩)
    exact ⟨n,pn,bn,by simpa only [Hidden.atIndex,ite_true] using ok⟩
  intro w b l law
  obtain ⟨n,_,big,ok⟩ := Hidden.service 1 w 0 (cp b l) l law
  exact ⟨n,llt (cpL _ _) big,llt (cpR _ _) big,
    by simpa only [Hidden.atIndex,nz,ite_false] using ok⟩

#print axioms hidden_table
end IU4102PreparedSplit
