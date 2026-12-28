import RelayElementaryCompositionNative
import WeftElementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

/-- A genuine internally represented prefix of the branch's cumulative
embeddings. The exact nominal Elementary formula is evaluated in the
original membership model, including at nonstandard internal stages. -/
def IterationPrefix (V : ZFCModel.{0}) (w zero Levels Edges A init S n P : V.obj) :=
  ∃ s, IsNext V n s ∧ V.Map P s S ∧ V.atPair P zero init ∧
    (∀ q, V.mem q s → ∃ B j, V.atPair Levels q B ∧ V.atPair P q j ∧ internalElementary V w A B j) ∧
    ∀ q, V.mem q n → ∃ r j t j', IsNext V q r ∧ V.atPair P q j ∧
      V.atPair Edges q t ∧ V.atPair P r j' ∧ ComposedGraph V j t j'

private theorem comp_form (p f q : Nat) :
    Uniform (fun M s => ComposedGraph M (s p) (s f) (s q)) := by
  unfold ComposedGraph
  repeat first | apply entryF | apply IU13B2.Dyadic.InternalTree.SyntaxAll.cond | apply con | apply allF | apply exF

private theorem next_form (a b : Nat) :
    Uniform (fun M s => IsNext M (s a) (s b)) := by
  unfold IsNext
  repeat first | apply memF | apply eqF | apply IU13B2.Dyadic.InternalTree.SyntaxAll.cond | apply dis | apply allF

private theorem next_iff {a b : V.obj} : IsNext V a b ↔ b = V.succ a := by
  constructor
  · intro h
    exact V.laws.ext _ _ (fun x => (h _).trans (V.mem_succ _ _).symm)
  · rintro rfl
    exact fun _ => V.mem_succ _ _

theorem iteration_prefix_form (w zslot Levels Edges A init S n P : Nat) :
    Uniform (fun M s => IterationPrefix M (s w) (s zslot) (s Levels) (s Edges) (s A) (s init) (s S) (s n) (s P)) := by
  unfold IterationPrefix
  repeat first | apply elementary_form | apply next_form | apply comp_form | apply IU13B2.Dyadic.InternalTree.Rise.graph_mapF | apply entryF | apply memF | apply toF | apply con | apply allF | apply exF

/-- Genuine cumulative branch maps for every internally finite stage.
Successor maps are the actual supplied original elementary edges, and
the prefix is one model-coded graph respecting exact composition.
No assertion of iterability or existence of a cofinal limit branch. -/
theorem finite_actual_iteration_prefix
    {Levels Edges A init S B E : V.obj}
    (lm : V.Map Levels V.omega B) (em : V.Map Edges V.omega E)
    (first : Elementary V A (V.app Levels V.empty) init)
    (step : ∀ q, V.mem q V.omega →
      Elementary V (V.app Levels q) (V.app Levels (V.succ q)) (V.app Edges q))
    (bounds : ∀ q, V.mem q V.omega → ∀ f, V.Map f A (V.app Levels q) → V.mem f S) :
    ∀ n, V.mem n V.omega →
      ∃ P, IterationPrefix V V.omega V.empty Levels Edges A init S n P := by
  refine V.induct
    (push V.omega (push V.empty (push Levels (push Edges (push A (push init (V.env S)))))))
    (fun s => ∃ P, IterationPrefix V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) P)
    (by
      obtain ⟨φ,h⟩ := exF (P := fun M s P => IterationPrefix M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) P)
        (iteration_prefix_form 2 3 4 5 6 7 8 1 0)
      exact ⟨φ,h V⟩) ?_ ?_
  · have zero := V.laws.infinity.1.1
    have is := bounds _ zero _ first.1
    obtain ⟨P,pm,const⟩ := Emb.constant (V.succ V.empty) is
    have ip : V.atPair P V.empty init := const _ (at_top _ _) ▸ (pm.2 _ (at_top _ _)).2
    refine ⟨P,_,(next_iff).mpr rfl,pm,ip,?_,?_⟩
    · intro q q0
      have eq : q = V.empty := ((V.mem_succ _ _).mp q0).elim
        (fun h => (V.laws.empty_spec _ h).elim) id
      subst q
      exact ⟨_,init,(lm.2 _ zero).2,ip,elementary_code.mpr first⟩
    · intro q q0
      exact (V.laws.empty_spec _ q0).elim
  · intro n nn hn
    change ∃ P, IterationPrefix V V.omega V.empty Levels Edges A init S n P at hn
    change ∃ P, IterationPrefix V V.omega V.empty Levels Edges A init S (V.succ n) P
    obtain ⟨P,r,nr,pm,zero,all,comp⟩ := hn
    have re := next_iff.mp nr
    subst r
    obtain ⟨B,j,nB,nj,ej⟩ := all _ (at_top _ _)
    have be := map_at lm nB
    subst B
    obtain ⟨w,ew,we⟩ := actual_elementary_composition (elementary_code.mp ej) (step _ nn)
    have nw := V.laws.infinity.1.2 _ nn
    obtain ⟨Q,qm,last,stays⟩ := gstar_append pm (bounds _ nw _ ew.1)
    have qzero : V.atPair Q V.empty init := by
      have z : V.mem V.empty (V.succ n) := by
        rcases ord_trichotomy_native (ord_mem V.omega_ord V.laws.infinity.1.1)
          (ord_mem V.omega_ord nn) with he|he|he
        · exact (V.mem_succ _ _).mpr (.inr he)
        · exact below_top he
        · exact (V.laws.empty_spec _ he).elim
      have rr := (stays _ z).trans (map_at pm zero)
      exact rr ▸ (qm.2 _ (below_top z)).2
    refine ⟨Q,_,next_iff.mpr rfl,qm,qzero,?_,?_⟩
    · intro p pp
      rcases (V.mem_succ _ _).mp pp with old|rfl
      · obtain ⟨B,f,lf,pf,ef⟩ := all _ old
        have eq := (stays _ old).trans (map_at pm pf)
        exact ⟨B,f,lf,eq ▸ (qm.2 _ pp).2,ef⟩
      · exact ⟨_,w,(lm.2 _ nw).2,last ▸ (qm.2 _ pp).2,elementary_code.mpr ew⟩
    · intro p pp
      rcases (V.mem_succ _ _).mp pp with old|pe
      · obtain ⟨r,j,t,j',sr,pj,et,pj',shape⟩ := comp _ old
        have eq := next_iff.mp sr
        subst r
        have rp : V.mem (V.succ p) (V.succ n) := by
          rcases ord_trichotomy_native (ordinal_succ_native (ord_mem (ord_mem V.omega_ord nn) old))
            (ord_mem V.omega_ord nn) with h|h|h
          · exact (V.mem_succ _ _).mpr (.inr h)
          · exact below_top h
          · rcases (V.mem_succ _ _).mp h with h|h
            · exact False.elim (not_self ((ord_mem V.omega_ord nn).1 _ old _ h))
            · exact False.elim (not_self (h ▸ old))
        have j_eq := (stays _ pp).trans (map_at pm pj)
        have j'_eq := (stays _ rp).trans (map_at pm pj')
        exact ⟨_,j,t,j',next_iff.mpr rfl,j_eq ▸ (qm.2 _ (below_top pp)).2,et,
          j'_eq ▸ (qm.2 _ (below_top rp)).2,shape⟩
      · subst p
        have j_eq := (stays _ (at_top _ _)).trans (map_at pm nj)
        have eMap := (step n nn).1
        have jMap := (elementary_code.mp ej).1
        have shape : ComposedGraph V j (V.app Edges n) w := by
          intro x y
          constructor
          · intro hit
            have xd := (pair_domain ew.1 hit).1
            have eq := (map_at ew.1 hit).symm.trans (we _ xd)
            exact ⟨_,(jMap.2 _ xd).2,eq.symm ▸ (eMap.2 _ (jMap.2 _ xd).1).2⟩
          · rintro ⟨z,jz,zy⟩
            have xd := (pair_domain jMap jz).1
            have eq := (we _ xd).trans ((congrArg (V.app (V.app Edges n)) (map_at jMap jz)).trans (map_at eMap zy))
            exact eq ▸ (ew.1.2 _ xd).2
        exact ⟨_,j,_,w,next_iff.mpr rfl,j_eq ▸ (qm.2 _ (below_top (at_top _ _))).2,
          (em.2 _ nn).2,last ▸ (qm.2 _ (at_top _ _)).2,shape⟩

end IU13B2.Dyadic.InternalTree.Loom
