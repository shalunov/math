import MoveConditions1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {X' S T z A w f g r q N F V C x y i : M.obj}

def Removed (M : ZFCModel.{0}) (S z T : M.obj) :=
  ∀ u, M.mem u T ↔ M.mem u S ∧ u ≠ z

theorem Removed.sub (p : Removed M S z T) : M.sub T S :=
  fun _ h => ((p _).mp h).1

theorem change_one (mx : M.Map x M.omega X) {y : M.obj} (hy : M.mem y X) (i : M.obj) :
    ∃ u, M.Map u M.omega X ∧ ∀ j, M.mem j M.omega →
      (j = i → M.app u j = y) ∧ (j ≠ i → M.app u j = M.app x j) := by
  obtain ⟨R,h⟩ := M.relate M.omega X (push i (push y (M.env x)))
    (fun s => (s 0 = s 2 → s 1 = s 3) ∧ (s 0 ≠ s 2 → M.atPair (s 4) (s 0) (s 1)))
    (by sets16410)
  change M.Rel M.omega X R (fun j b => (j = i → b = y) ∧ (j ≠ i → M.atPair x j b)) at h
  obtain ⟨u,m,d⟩ := ZFCModel.select h (fun j hj => by
    by_cases e : j = i
    · exact ⟨y,hy,fun _ => rfl,fun n => (n e).elim⟩
    · exact ⟨_,(mx.2 _ hj).1,fun k => (e k).elim,fun _ => (mx.2 _ hj).2⟩)
  exact ⟨u,m,fun _ hj => ⟨(d _ hj).1,fun n => (map_at mx ((d _ hj).2 n)).symm⟩⟩

theorem Removed.omit (del : Removed M S z T) (s : M.sub S A) (hz : M.mem z S)
    (mw : M.Map w A M.omega) (inj : M.InjOn w A) {j t : M.obj}
    (p : Spot M T w f j t) : j ≠ M.app w z := by
  obtain ⟨u,b,_,d⟩ := p
  obtain ⟨a,c⟩ := (del _).mp b
  exact fun e => c (inj _ _ (s _ a) (s _ hz) ((map_at mw d).trans e))

theorem project_slot (cal : Calculus M X V F) (hc : M.mem C F)
    (mw : M.Map w A M.omega) (T f : M.obj) :
    ∃ D, M.mem D F ∧ ∀ x, M.mem x D ↔
      M.mem x V ∧ ∃ y, M.mem y C ∧ Same M T w f x y := by
  obtain ⟨L,l⟩ := M.relate M.omega M.omega (push T (push w (M.env f)))
    (fun s => s 0 = s 1 ∧ ∃ t, Spot M (s 2) (s 3) (s 4) (s 0) t)
    (by unfold Spot; sets16410)
  change M.Rel M.omega M.omega L (fun i j => i = j ∧ ∃ t, Spot M T w f i t) at l
  obtain ⟨D,a,b⟩ := cal.join cal.top hc (L := L) l.1 (no_links M)
  refine ⟨D,a,fun x => (b _).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · rintro ⟨y,hy,r,_⟩
    refine ⟨y,hy,?_⟩
    rintro i t u v ⟨z,hz,p,q⟩
    have hi := (pair_domain mw q).2
    exact r _ _ u v ((l.2 _ _ hi hi).mpr ⟨rfl,t,z,hz,p,q⟩)
  · rintro ⟨y,hy,r⟩
    refine ⟨y,hy,?_,empty_match _ _ _⟩
    intro i j u v p
    obtain ⟨rfl,t,d⟩ := ((domain_rel l _ _).mp p).2.2
    exact r _ _ u v d

theorem Removed.fill (del : Removed M S z T) (s : M.sub S A) (hz : M.mem z S)
    (mw : M.Map w A M.omega) (inj : M.InjOn w A) (mr : M.Map r M.K X)
    (nf : Naming M F N r f) (hi : M.mem i M.K) (e : M.app f i = z)
    (mx : M.Map x M.omega X) (b : Fits M T w f r x) :
    ∃ u, M.Map u M.omega X ∧ Fits M S w f r u ∧ Same M T w f x u := by
  obtain ⟨u,m,d⟩ := change_one mx (mr.2 _ hi).1 (M.app w z)
  refine ⟨u,m,(fits_iff m mr nf mw S).mpr ?_,(same_iff mx m mw T f).mpr ?_⟩
  · rintro j t ⟨a,ha,p,q⟩
    have h := (pair_domain mw q).2
    by_cases k : a = z
    · subst a
      have eq := nf.inj _ _ (pair_domain nf.1 p).1 hi ((map_at nf.1 p).trans e.symm)
      exact eq.symm ▸ (d j h).1 (map_at mw q).symm
    · have sp : Spot M T w f j t := ⟨_,(del _).mpr ⟨ha,k⟩,p,q⟩
      exact ((d _ h).2 (del.omit s hz mw inj sp)).trans ((fits_iff mx mr nf mw T).mp b _ _ sp)
  · rintro j t ⟨a,ha,p,q⟩
    have sp : Spot M T w f j t := ⟨a,ha,p,q⟩
    exact ((d _ (pair_domain mw q).2).2 (del.omit s hz mw inj sp)).symm

end IU1796.History
