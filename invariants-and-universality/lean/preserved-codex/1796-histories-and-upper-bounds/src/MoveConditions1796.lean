import GreatestLabel1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {F V N S A w f g r q C i x y : M.obj}

def Fits (M : ZFCModel.{0}) (S w f r x : M.obj) :=
  ∀ j t a b, Spot M S w f j t → M.atPair x j a → M.atPair r t b → a = b

def Same (M : ZFCModel.{0}) (S w f x y : M.obj) :=
  ∀ j t a b, Spot M S w f j t → M.atPair x j a → M.atPair y j b → a = b

def Good (M : ZFCModel.{0}) (V S w f r C : M.obj) :=
  (∀ x, M.mem x V → Fits M S w f r x → M.mem x C) ∧
  ∀ x y, M.mem x C → M.mem y V → Same M S w f x y → M.mem y C

theorem fits_iff (mx : M.Map x M.omega X) (mr : M.Map r M.K X)
    (nf : Naming M F N r f) (mw : M.Map w A M.omega) (S : M.obj) :
    Fits M S w f r x ↔ ∀ j t, Spot M S w f j t → M.app x j = M.app r t := by
  constructor
  · rintro h j t p
    obtain ⟨z,hz,a,b⟩ := p
    exact h _ _ _ _ ⟨z,hz,a,b⟩
      (mx.2 _ (pair_domain mw b).2).2 (mr.2 _ (pair_domain nf.1 a).1).2
  · intro h j t a b p u v
    rw [← map_at mx u,← map_at mr v]
    exact h _ _ p

theorem same_iff (mx : M.Map x M.omega X) (my' : M.Map y M.omega X)
    (mw : M.Map w A M.omega) (S f : M.obj) :
    Same M S w f x y ↔ ∀ j t, Spot M S w f j t → M.app x j = M.app y j := by
  constructor
  · intro h j t p
    have hj : M.mem j M.omega := by
      obtain ⟨_,_,_,b⟩ := p
      exact (pair_domain mw b).2
    exact h _ _ _ _ p (mx.2 _ hj).2 (my'.2 _ hj).2
  · intro h j t a b p u v
    rw [← map_at mx u,← map_at my' v]
    exact h _ _ p

theorem index_map (nf : Naming M F N r f) (mw : M.Map w A M.omega)
    (inj : M.InjOn w A) (sub : M.sub S A) (h : MaxLevel M S i) :
    ∃ j, M.Map j M.omega (M.succ i) ∧ ∀ a t, Spot M S w f a t → M.app j a = t := by
  obtain ⟨R,u⟩ := M.relate M.omega (M.succ i) (push S (push w (M.env f)))
    (fun s => ∀ t, Spot M (s 2) (s 3) (s 4) (s 0) t → s 1 = t)
    (by unfold Spot; sets16410)
  change M.Rel M.omega (M.succ i) R (fun a b => ∀ t, Spot M S w f a t → b = t) at u
  obtain ⟨j,m,c⟩ := ZFCModel.select u (fun a _ => by
    by_cases yes : ∃ t, Spot M S w f a t
    · obtain ⟨t,p⟩ := yes
      exact ⟨t,h.low nf p,fun _ v => Spot.unique nf mw inj sub p v⟩
    · exact ⟨i,(M.mem_succ _ _).mpr (.inr rfl),fun _ v => (yes ⟨_,v⟩).elim⟩)
  refine ⟨j,m,?_⟩
  rintro a t ⟨z,hz,e,d⟩
  exact c _ (pair_domain mw d).2 t ⟨z,hz,e,d⟩

/-- A maximal common label moves a cylinder condition between rows,
    without identifying the values of the two original tuples. -/
theorem Good.move (a : Good M V S w f r C) (cal : Calculus M X V F)
    (hc : M.mem C F) (mr : M.Map r M.K X) (mq : M.Map q M.K X)
    (nf : Naming M F N r f) (ng : Naming M F N q g)
    (mw : M.Map w A M.omega) (inj : M.InjOn w A) (sub : M.sub S A)
    (hi : M.mem i M.K) (e : M.app f i = M.app g i) (h : MaxLevel M S i) :
    Good M V S w g q C := by
  have mv := fun j t (p : Spot M S w f j t) => p.migrate nf ng hi e h
  refine ⟨?_,fun _ _ hx hy l => a.2 _ _ hx hy (fun j t _ _ p => l _ _ _ _ (mv j t p))⟩
  intro x hx l
  obtain ⟨j,m,c⟩ := index_map nf mw inj sub h
  have b := widen m (succ_inside hi M.laws.K_spec.1.1.1)
  obtain ⟨y,v,d⟩ := post b mr
  have vy := (cal.space _).mpr v
  have cy : M.mem y C := by
    apply a.1 y vy
    apply (fits_iff v mr nf mw S).mpr
    rintro u t ⟨z,hz,p,k⟩
    rw [d _ (pair_domain mw k).2,c u t ⟨z,hz,p,k⟩]
  have label := nf.2 _ hi
  have tr := label.transfer (e.symm ▸ ng.2 _ hi :
    Label M M.omega F q i (M.app f i)) hc m
  obtain ⟨z,hz,p⟩ := tr.mp ⟨y,cy,(subst_iff mr b v).mpr d⟩
  have mz := cal.semantics C hc _ hz
  have mx := (cal.space _).mp hx
  apply a.2 z x hz hx
  apply (same_iff mz mx mw S f).mpr
  rintro u t ⟨l',l0,l1,l2⟩
  have spot : Spot M S w f u t := ⟨l',l0,l1,l2⟩
  rw [(subst_iff mq b mz).mp p _ (pair_domain mw l2).2,c u t spot]
  exact ((fits_iff mx mq ng mw S).mp l _ _ (mv _ _ spot)).symm

end IU1796.History
