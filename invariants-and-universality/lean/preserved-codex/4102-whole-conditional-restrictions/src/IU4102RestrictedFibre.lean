import IU4102RestrictedHidden
import IU4102ProjectClasses

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath
open IU4101LookupBank

theorem restricted_parent (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d k)) (sub' : M.sub H (alphabet (bookOf s h) t k))
    {w : M.obj} (vis : ParentVisible s H d w k) (eq : Restricted s H d t k i m n)
    (p : PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v)
    (q : PhysicalParent M.omega s.P.a s.L s.W i n.v w l.v) :
    SameView (bookOf s h) d t w r l := by
  have wk := s.trees.gap s.P.H s.zero s.allocation pr ia p
  have fields := (restriction_iff_fields s h ia pr sub sub').mp eq
  apply (parent_agreement s h ia pr wk vis p q).mp
  apply fields.parent
  rw [packet_parent s d p,parentFrom,lo_cp]
  exact nz

theorem restricted_siblings (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d k))
    (vis : ∀ (w : M.obj) (r : N M),
      PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v → ParentVisible s H d w k)
    (eq : Restricted s H d d k i m n) :
    Siblings M.omega s.P.a s.L s.W i m.v n.v := by
  intro w x
  have same (r l : N M)
      (p : PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v)
      (q : PhysicalParent M.omega s.P.a s.L s.W i n.v w l.v) : r = l :=
    self_view s h act hd (s.trees.height.1 _ ia _ (s.trees.parentType p).1)
      (restricted_parent s h ia pr sub sub (vis _ _ p) eq p q)
  constructor
  · intro p
    let r : N M := ⟨x,(s.trees.parentType p).2.1⟩
    obtain ⟨l,q⟩ := sibling_parent s (k:=m) (n:=r) p n
    rw [← same r l p q] at q
    exact q
  intro q
  let l : N M := ⟨x,(s.trees.parentType q).2.1⟩
  obtain ⟨r,p⟩ := sibling_parent s (k:=n) (n:=l) q m
  rw [same r l p q] at p
  exact p

theorem restricted_integer (eq : Restricted s H d t k i m n) :
    integer (full s d i m) = integer (full s t i n) := by
  have e := congrArg lo (eq (cp 0 0) (cp 0 0) (empty_over s _ _ _) ⟨rfl,by
    intro j hj
    rw [lo_cp] at hj
    exact (lt0 _ hj).elim⟩)
  simpa only [trial,restriction,integer,recordPart,IU4101RenderedRestrictionWords.datum,
    withTests,lo_cp,hi_cp] using e

def freshInteger (s : Setting M) (d i : M.obj) (b : N M) :=
  S (stack (fun m => integer (full s d i m)) b)

theorem fresh_integer (H k : M.obj) (eq : integer (full s d i n) = freshInteger s d i b) :
    ∀ l, l < b → ¬ Restricted s H d d k i n l := by
  have ok : Inside (fun m => integer (full s d i m)) := graph_exists
    (all_packet_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const i)
      (Num.norm (V.root M))).hi.hi.hi.hi.lo
  intro l lt bad
  have p := (restricted_integer s bad).symm.trans eq
  exact nlt (stack_traces_bound ok lt) (by rw [p]; exact next _)

theorem empty_rows (d : M.obj) (u : N M) :
    Distinct s.P s.B s.C s.E d u (cp 0 0) := by
  intro j l hj
  rw [lo_cp] at hj
  exact (lt0 j hj).elim

theorem restricted_fresh (ia : M.mem i s.P.a) (pr : IU4102.succ k i) (H d : M.obj) (m b : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      ∀ l, l < b → ¬ Restricted s H d d k i n l := by
  obtain ⟨n,sib,eq⟩ := put_code s ia pr m (freshInteger s d i b) (cp 0 0) _ (empty_rows s d _)
  exact ⟨n,sib,fresh_integer s H k (realize_code_fields s (full_ranks s ia pr d n) eq).1⟩

theorem kept_empty (H d : M.obj) (u : N M) (len : lo (triples a) = 0) :
    lo (keptAt s H d u a) = 0 :=
  (kept_all s H d u a (fun j hj => (lt0 j (len ▸ hj)).elim)).1.trans len

theorem restricted_common (act : Actual s h D₀) (e : Earlier s h d t k)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) (m b : N M) :
    let H := shared (bookOf s h) d t k
    ∃ n r : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      Restricted s H d t k i n r ∧ ∀ l, l < b → ¬ Restricted s H d d k i n l := by
  let H := shared (bookOf s h) d t k
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  let y := freshInteger s d i b
  obtain ⟨n,sib,eq⟩ := put_code s ia pr m y (cp 0 0) _ (empty_rows s d _)
  have leg : LogicalRecord s.P s.B s.C s.E t u z
      (recordAt s.P s.B s.C s.E t u z (cp y (cp (cp 0 0) (cp 0 0)))) :=
    encoded_record.mpr ⟨_,by rw [hi_cp,hi_cp]; exact empty_rows s t u,rfl⟩
  obtain ⟨r,par,er⟩ := put_across s h act e ia pr n leg
  obtain ⟨sn,wn,ln,_⟩ := realize_code_fields s (full_ranks s ia pr d n) eq
  obtain ⟨sr,wr,lr,_⟩ := realize_code_fields s (full_ranks s ia pr t r) er
  have kn := kept_empty s H d u (a:=full s d i n) (ln.trans (lo_cp _ _))
  have kr := kept_empty s H t u (a:=full s t i r) (lr.trans (lo_cp _ _))
  refine ⟨n,r,sib,restricted_of_fields s ia pr
    ⟨sn.trans sr.symm,par.1,par.2,⟨wn.1.trans wr.1.symm,?_⟩,kn.trans kr.symm,?_⟩,
    fresh_integer s _ _ sn⟩
  · intro j hj
    rw [wn.1,lo_cp] at hj
    exact (lt0 j hj).elim
  exact fun j hj => (lt0 j (kn ▸ hj)).elim

theorem restricted_classes (act : Actual s h D₀) (e : Earlier s h d t k)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) :
    ProjectClasses s i (Restricted s (shared (bookOf s h) d t k) d d k i)
      (Private (bookOf s h) d t k) := by
  let H := shared (bookOf s h) d t k
  have sub := shared_left (bookOf s h) d t k
  refine ⟨restricted_code s _ _ _ _ _,restricted_refl s e.left ia pr _,
    restricted_symm s,restricted_trans s h sub,?_,restricted_fresh s ia pr _ _,
    fun one _ _ => (singleton_unique s h act e.left ia pr one).mp,?_⟩
  · intro m n eq
    exact restricted_siblings s h act e.left ia pr sub
      (fun _ _ p => visible_shared s h e (s.trees.gap s.P.H s.zero s.allocation pr ia p)) eq
  rintro ⟨x,hx,miss⟩
  exact restricted_many s h e.left ia pr sub ⟨x,hx,fun hx' => miss (shared_right _ _ _ _ _ hx')⟩

#print axioms restricted_parent
#print axioms restricted_siblings
#print axioms restricted_fresh
#print axioms restricted_common
#print axioms restricted_classes
end IU4102PreparedSplit
