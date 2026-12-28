import SharpMarkedFiniteMaps
import SharpPrefixAssignment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpInternalLex (V : ZFCModel.{0}) (R n f g : V.obj) : Prop :=
  ∃ i x y, V.mem i n ∧ sharpAssignmentAgree V i f g ∧
    V.atPair f i x ∧ V.atPair g i y ∧ V.atPair R x y

def sharpInternalLexLeast (V : ZFCModel.{0}) (U R n : V.obj) : Prop :=
  ∀ S, (∀ g, V.mem g S → V.Map g n U) → (∃ g, V.mem g S) →
    ∃ f, V.mem f S ∧ ∀ g, V.mem g S → f = g ∨ sharpInternalLex V R n f g

theorem sharp_internal_lex_def (V : ZFCModel.{0}) (R n f g : Nat) :
    V.D (fun s => sharpInternalLex V (s R) (s n) (s f) (s g)) := by
  unfold sharpInternalLex
  apply D.some
  apply D.some
  apply D.some
  exact (D.atom V 2 (n+3)).both ((sharp_assignment_agree_def V 2 (f+3) (g+3)).both
    ((D.atPair V (f+3) 2 1).both ((D.atPair V (g+3) 2 0).both (D.atPair V (R+3) 1 0))))

theorem sharp_internal_lex_least_def (V : ZFCModel.{0}) (U R n : Nat) :
    V.D (fun s => sharpInternalLexLeast V (s U) (s R) (s n)) := by
  unfold sharpInternalLexLeast
  apply D.every
  apply D.imp
  · exact D.every ((D.atom V 0 1).imp (D.graph V 0 (n+2) (U+2)))
  · apply D.imp (D.some (D.atom V 0 1))
    apply D.some
    apply D.both (D.atom V 0 1)
    exact D.every ((D.atom V 0 2).imp ((D.equal V 1 0).either (sharp_internal_lex_def V (R+3) (n+3) 1 0)))

theorem sharp_restrict_assignment {U n m f : V.obj} (h : V.Map f n U) (sub : V.sub m n) :
    ∃ g, V.Map g m U ∧ sharpAssignmentAgree V m f g := by
  obtain ⟨r,rel⟩ := V.relate m U (V.env f) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel m U r (fun i y => V.atPair f i y) at rel
  obtain ⟨rm,rr⟩ := rel.map (fun i hi => ⟨_,(h.2 _ (sub _ hi)).1,(h.2 _ (sub _ hi)).2,
    fun _ _ e => (map_at h e).symm⟩)
  refine ⟨r,rm,fun i y hi => ?_⟩
  constructor
  · intro e
    exact (rel.2 _ _ hi (pair_domain h e).2).mpr e
  · intro e
    exact (rel.2 _ _ hi (pair_domain rm e).2).mp e

theorem sharp_internal_finite_lex_well (V : ZFCModel.{0}) {U R : V.obj}
    (least : ∀ S, V.sub S U → (∃ x, V.mem x S) →
      ∃ x, V.mem x S ∧ ∀ y, V.mem y S → x = y ∨ V.atPair R x y) :
    ∀ n, V.mem n V.omega → sharpInternalLexLeast V U R n := by
  obtain ⟨Bad,readBad⟩ := V.cut V.omega (push U (V.env R)) (fun s =>
    ¬ sharpInternalLexLeast V (s 1) (s 2) (s 0)) ((sharp_internal_lex_least_def V 1 2 0).neg)
  change ∀ i, V.mem i Bad ↔ V.mem i V.omega ∧ ¬ sharpInternalLexLeast V U R i at readBad
  intro n nω
  by_contra fail
  obtain ⟨k,kB,min⟩ := V.laws.foundation Bad (nonempty_set ((readBad _).mpr ⟨nω,fail⟩))
  obtain ⟨kω,bad⟩ := (readBad _).mp kB
  apply bad
  rintro S maps ⟨f0,h0⟩
  rcases V.pred k kω with rfl|⟨m,mω,rfl⟩
  · have empties (f : V.obj) (fs : V.mem f S) : f = V.empty :=
      V.laws.ext _ _ fun z => ⟨fun h =>
        let ⟨i,hi,_⟩ := (maps _ fs).1 _ h; (V.laws.empty_spec i hi).elim,
        fun h => (V.laws.empty_spec z h).elim⟩
    exact ⟨f0,h0,fun f fs => .inl ((empties _ h0).trans (empties _ fs).symm)⟩
  · have mm : V.mem m (V.succ m) := (V.mem_succ _ _).mpr (.inr rfl)
    have sub (p : V.obj) (h : V.mem p m) : V.mem p (V.succ m) := (V.mem_succ _ _).mpr (.inl h)
    have old : sharpInternalLexLeast V U R m := Classical.byContradiction fun no =>
      min _ mm ((readBad _).mpr ⟨mω,no⟩)
    obtain ⟨E,rep⟩ := V.map_space m U
    obtain ⟨S₀,rs⟩ := V.cut E (push S (V.env m))
      (fun s => ∃ f, V.mem f (s 1) ∧ sharpAssignmentAgree V (s 2) f (s 0))
      (D.some ((D.atom V 0 2).both (sharp_assignment_agree_def V 3 0 1)))
    change ∀ p, V.mem p S₀ ↔ V.mem p E ∧ ∃ f, V.mem f S ∧ sharpAssignmentAgree V m f p at rs
    obtain ⟨r0,r0m,r0a⟩ := sharp_restrict_assignment (maps _ h0) sub
    obtain ⟨p,pS,pa⟩ := old S₀ (fun g gs => (rep g).mp ((rs g).mp gs).1)
      ⟨r0,(rs _).mpr ⟨(rep _).mpr r0m,f0,h0,r0a⟩⟩
    obtain ⟨_,f1,f1s,f1a⟩ := (rs _).mp pS
    obtain ⟨Y,rY⟩ := V.cut U (push S (push m (V.env p)))
      (fun s => ∃ f, V.mem f (s 1) ∧ sharpAssignmentAgree V (s 2) f (s 3) ∧ V.atPair f (s 2) (s 0))
      (D.some ((D.atom V 0 2).both ((sharp_assignment_agree_def V 3 0 4).both (D.atPair V 0 3 1))))
    change ∀ y, V.mem y Y ↔ V.mem y U ∧
      ∃ f, V.mem f S ∧ sharpAssignmentAgree V m f p ∧ V.atPair f m y at rY
    have f1m := (maps _ f1s).2 m mm
    obtain ⟨x,xY,mx⟩ := least Y (fun y h => ((rY y).mp h).1)
      ⟨_,(rY _).mpr ⟨f1m.1,f1,f1s,f1a,f1m.2⟩⟩
    obtain ⟨_,f,fs,fa,fx⟩ := (rY x).mp xY
    refine ⟨f,fs,?_⟩
    intro g gs
    obtain ⟨q,qm,qg⟩ := sharp_restrict_assignment (maps _ gs) sub
    have qS := (rs _).mpr ⟨(rep _).mpr qm,g,gs,qg⟩
    rcases pa q qS with pq|lex
    · subst q
      have both (i y : V.obj) (hi : V.mem i m) :
          V.atPair f i y ↔ V.atPair g i y := (fa _ _ hi).trans (qg _ _ hi).symm
      have gY : V.mem (V.app g m) Y := (rY _).mpr
        ⟨((maps _ gs).2 _ mm).1,g,gs,qg,((maps _ gs).2 _ mm).2⟩
      rcases mx _ gY with eq|edge
      · apply Or.inl
        have point (i : V.obj) (hi : V.mem i (V.succ m)) : V.app f i = V.app g i := by
          rcases (V.mem_succ _ _).mp hi with im|rfl
          · exact map_at (maps _ fs) ((both i _ im).mpr ((maps _ gs).2 _ hi).2)
          · exact (map_at (maps _ fs) fx).trans eq
        apply V.laws.ext
        intro z
        constructor
        · intro zf
          obtain ⟨i,hi,rfl⟩ := (maps _ fs).1 _ zf
          exact (point i hi).symm ▸ ((maps _ gs).2 _ hi).2
        · intro zg
          obtain ⟨i,hi,rfl⟩ := (maps _ gs).1 _ zg
          exact (point i hi) ▸ ((maps _ fs).2 _ hi).2
      · exact .inr ⟨m,x,_,mm,both,fx,((maps _ gs).2 _ mm).2,edge⟩
    · obtain ⟨i,v,w,im,pr,pv,qw,edge⟩ := lex
      have smaller (j : V.obj) (ji : V.mem j i) : V.mem j m := (ord_mem V.omega_ord mω).1 _ im _ ji
      have eq (j y : V.obj) (ji : V.mem j i) :
          V.atPair f j y ↔ V.atPair g j y :=
        (fa _ _ (smaller _ ji)).trans ((pr _ _ ji).trans (qg _ _ (smaller _ ji)).symm)
      exact .inr ⟨i,v,w,sub _ im,eq,(fa _ _ im).mpr pv,(qg _ _ im).mpr qw,edge⟩

end IU13B2.Dyadic.InternalTree.Loom
