import SharpActualEMProfileGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}


variable {G : SharpEMDecoder V}

/-- Every sufficient body prefix actually reads the changed first
name. Earlier common parameters and the entire unchanged suffix
remain in the permitted assignment relation. -/
theorem SharpEMFront.read (f : SharpEMFront V Y W i j n s t)
    (ab : sharpEMReadPair V A W i n s t a b)
    (cut : sharpEMCutFrame V A v W Q D E T)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d)
    (diff : ¬ (V.atPair T p a ↔ V.atPair T p b)) :
    ∀ m, sharpEMBodyBound V d m →
      ∃ h, V.mem h m ∧ V.app a h = j ∧ V.app b h = i := by
  intro m bound
  apply Classical.byContradiction
  intro none
  have same (h) (hm : V.mem h m) : V.app a h = V.app b h := by
    rcases ab.2.2 _ (V.omega_ord.1 _ bound.1 _ hm) with ⟨e,_⟩|⟨u,un,x,y⟩
    · exact e
    by_cases z : u = V.empty
    · subst u
      exact (none ⟨h,hm,x.symm.trans f.hi,y.symm.trans f.lo⟩).elim
    exact x.symm.trans ((f.rest _ un z).trans y)
  have test := bound.2 _ _ _ _ _ _ _ cut.2 ab.1 ab.2.1 same
  apply diff
  rw [sharp_actual_em_quantifier_clause G cut.2 pc dc pd ab.1,
    sharp_actual_em_quantifier_clause G cut.2 pc dc pd ab.2.1]
  exact forall_congr' fun y => imp_congr_right (test y)

/-- An endpoint-minimal, then rank-minimal obstruction. The assigned
names of the unchanged suffix are available at every intermediate
point. The guard conclusions concern the original failed assignment. -/
def sharpEMFrontTrial (G : SharpEMDecoder V) (A Y W Q E T : V.obj) :=
  ∃ i j n s t a b p d y,
    SharpEMFront V Y W i j n s t ∧ sharpEMReadPair V A W i n s t a b ∧
    SharpEMFrontMin G A Y W T j p ∧
    (∀ m, sharpEMBodyBound V d m → ∃ h, V.mem h m ∧ V.app a h = j ∧ V.app b h = i) ∧
    ¬ sharpEMFlat G p ∧ ¬ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d ∧
    sharpEMFrontProfile G A Y W Q T i j n s t a b p d ∧
    ((SharpEMTupleFailure G A W i n s t E T p d a b y ∧
      sharpEMLeastFailure V W Q T d b y ∧
      (sharpEMGuarded G d → V.Ordinal y ∧ sharpEMLaterGuard V n s t b y)) ∨
     (SharpEMTupleFailure G A W i n t s E T p d b a y ∧
      sharpEMLeastFailure V W Q T d a y ∧
      (∀ l, V.mem l Y → V.mem l j → ¬ V.mem y l) ∧
      (sharpEMGuarded G d → V.Ordinal y ∧ (sharpEMLaterGuard V n s t a y ∨ V.mem y j))))

theorem SharpEMRealizationTest.front_trial (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D E T) :
    ¬ sharpEMFrameGood V A W D T (fun x => V.mem x Y) ↔ sharpEMFrontTrial G A Y W Q E T := by
  have ce := sharp_actual_em_internal_frame_codes G cut.2
  rw [ce]
  constructor
  · intro fail
    obtain ⟨j,p,mn,i,n,s,t,a,b,f,ab,diff⟩ :=
      sharp_actual_em_front_min G q.facts.bound q.facts.mark q.low_ord fail
    obtain ⟨d,y,bad⟩ := mn.selector q cut f ab diff
    have ord (x) (xy : V.mem x Y) := q.ord xy
    have lv := sharp_actual_em_forcing_tail_limit q.facts.mark q.tail q.hv
    have dc : V.mem d G.C := bad.elim (fun e => e.1.body) (fun e => e.1.body)
    have pd : V.atPair G.Bdy p d := bad.elim (fun e => e.1.edge) (fun e => e.1.edge)
    have prof := mn.profile q cut f ab diff dc pd
    refine ⟨i,j,n,s,t,a,b,p,d,y,f,ab,mn,f.read ab cut mn.code dc pd diff,?_,?_,prof,?_⟩
    · exact fun flat => diff (sharp_actual_em_flat_truth G cut lv q.facts.bound
        q.facts.mark ord f.base f.len f.upper f.lower ab.1 ab.2.1 ab.2.2 flat)
    · intro plain
      have eq := sharp_actual_em_plain_selectors G cut lv q.facts.bound q.facts.mark
        ord f.base f.len f.upper f.lower ab.1 ab.2.1 ab.2.2 dc plain
      rw [sharp_actual_em_negative_domain G cut mn.code dc pd ab.1,
        sharp_actual_em_negative_domain G cut mn.code dc pd ab.2.1] at eq
      exact diff (not_iff_not.mp eq)
    · rcases bad with ⟨e,least⟩|⟨e,least⟩
      · exact .inl ⟨e,least,q.guard_lower cut f e least⟩
      exact .inr ⟨e,least,q.guard_upper cut f prof e least⟩
  rintro ⟨i,j,n,s,t,a,b,p,d,y,f,ab,mn,_,_,_,_,bad⟩ good
  have eq := good i f.base n f.len s t f.upper f.lower a b ab.1 ab.2.1 ab.2.2 p mn.code
  exact bad.elim (fun e => e.1.no (eq.mp e.1.yes)) (fun e => e.1.no (eq.mpr e.1.yes))

theorem SharpEMRealizationTest.changed_front (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D E T) :
    sharpEMChangedTrial G A Y W Q E T ↔ sharpEMFrontTrial G A Y W Q E T := by
  have eq := (sharp_actual_em_negative_step G cut q.facts.bound q.facts.mark q.low_ord).symm.trans
    (q.changed G cut)
  rw [← q.front_trial G cut,eq]
  exact Classical.not_not.symm

end IU13B2.Dyadic.InternalTree.Loom
