import IU4102HiddenKeyDigits
import IU4102HiddenKeyRows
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

structure Body (s : Setting M) (H d : M.obj) (u a b c W : N M) : Prop where
  source : sRank b = sRank a
  target : rRank b = rRank a
  par : parentPart b = parentPart a
  scalar : integer b = integer a
  word : main b = main a
  keys : Distinct s.P s.B s.C s.E d u (triples b)
  count : lo (keptAt s H d u a) = c
  more : c < lo (triples b)
  before : ∀ j, j < c → oldTriple b j = oldTriple a (look (keptAt s H d u a) j)
  extra : ∀ j, j < lo (triples b) → c ≤ j →
    ¬ KeptBy s H d u b j ∧ hi (hi (oldTriple b j)) = W

def HasKey (s : Setting M) (d : M.obj) (u b c U : N M) :=
  ∃ j, j < lo (triples b) ∧ c ≤ j ∧ IU4101RecordKeyFilter.Seen s.P s.B s.C s.E d u U (triples b) j

theorem make_body (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (priv : ∃ x, M.mem x (alphabet (bookOf s h) d k) ∧ ¬ M.mem x H)
    (m low W : N M)
    (off : ∀ m, m < lo low → ¬ Over s H d k (hi (term (bookOf s h) d k (look low m)))) :
    ∃ b c, Body s H d (rankIndex s.P k) (full s d i m) b c W ∧
      ∀ j, j < lo low → HasKey s d (rankIndex s.P k) b c (hi (term (bookOf s h) d k (look low j))) := by
  let u := rankIndex s.P k
  let a := full s d i m
  let w := keptAt s H d u a
  let y := visiblePart s H d u a
  obtain ⟨v,pos,dist,hidden,cover⟩ := key_roster s h priv low W off
  let t := append y v
  let b := setTriples a t
  obtain ⟨sr,rr,_,par,sc,mn,tail⟩ := set_triples_read a t
  change triples b = t at tail
  obtain ⟨len,read⟩ := visible_read s H d u a
  have left (j : N M) (hj : j < lo y) : look t j = oldTriple a (look w j) :=
    ((append_left y v).2 j hj).trans (read j (len ▸ hj))
  have prev (j : N M) (hj : j < lo y) : M.mem (keyAt s.P s.B s.C s.E d u (look t j)) H :=
    (left j hj).symm ▸ (kept_old s H d u a (len ▸ hj)).2
  have tl : lo t = plus (lo y) (lo v) := append_length _ _
  have split (j : N M) (hj : j < lo t) := append_index_cases (lo y) (lo v) j (tl ▸ hj)
  have right (l : N M) (hl : l < lo v) : look t (plus (lo y) l) = look v l := append_read_right _ _ hl
  have dt : Distinct s.P s.B s.C s.E d u t := by
    intro j l jh lh ne eq
    rcases split j jh with j'|⟨p,hp,rfl⟩ <;> rcases split l lh with l'|⟨q,hq,rfl⟩
    · rw [left j j',left l l'] at eq
      exact full_distinct s ia pr d m _ _ (kept_old s H d u a (len ▸ j')).1
        (kept_old s H d u a (len ▸ l')).1 (fun same => ne
          (position_inj (kept_by_code s H d u a) _ (len ▸ j') (len ▸ l') same)) eq
    · rw [right _ hq] at eq
      exact (hidden _ hq).1 (eq ▸ prev _ j')
    · rw [right _ hp] at eq
      exact (hidden _ hp).1 (eq.symm ▸ prev _ l')
    rw [right _ hp,right _ hq] at eq
    exact dist p q hp hq (fun h => ne (congrArg (plus (lo y)) h)) eq
  refine ⟨b,lo y,⟨sr,rr,par,sc,mn,tail.symm ▸ dt,len.symm,?_,?_,?_⟩,?_⟩
  · rw [tail,tl]
    simpa only [plus_zero_right] using plus_strict_right (lo y) pos
  · intro j hj
    rw [oldTriple,tail]
    exact left j hj
  · intro j hj cj
    rw [tail] at hj
    obtain ⟨p,hp,rfl⟩ := (split j hj).resolve_left (nlt cj)
    unfold KeptBy oldTriple
    rw [tail,right _ hp]
    exact hidden _ hp
  intro j hj
  obtain ⟨l,hl,x,hx,key⟩ := cover j hj
  unfold HasKey
  rw [tail,tl]
  refine ⟨plus (lo y) l,plus_strict_right _ hl,leP _ _,x,hx,?_⟩
  rw [right _ hl]
  exact key

variable {cut W : N M}

theorem Body.last_word (body : Body s H d u a b cut W) (z : N M) :
    ∀ x, Occurs s d z W x → Occurs s d z (physicalWord s.P b) x := by
  intro x hit
  rcases casesN (lo (triples b)) with no|⟨j,e⟩
  · exact (lt0 _ (no ▸ body.more)).elim
  have hj : j < lo (triples b) := by rw [e]; exact next _
  have old : cut ≤ j := ltS.mp (e ▸ body.more)
  rw [physicalWord,e,word_prefix_succ,(body.extra j hj old).2]
  exact occurs_append s hit

theorem Body.refill_distinct (body : Body s H d u a b cut W) (n : N M) :
    Distinct s.P s.B s.C s.E d u (triples (refill b cut n)) := by
  intro j l hj hl ne eq
  rw [(refilled b cut n).2.2.2.2.2] at hj hl
  change symbolAt s.P s.B s.C s.E d u (lo (oldTriple (refill b cut n) j)) =
    symbolAt s.P s.B s.C s.E d u (lo (oldTriple (refill b cut n) l)) at eq
  rw [(refilled_row b cut n hj).1,(refilled_row b cut n hl).1] at eq
  exact body.keys _ _ hj hl ne eq

end Hidden
#print axioms Hidden.make_body
#print axioms Hidden.Body.last_word
#print axioms Hidden.Body.refill_distinct
end IU4102PreparedSplit
