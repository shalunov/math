import ActionTypes16412

/-! Close a family of K permutations under internal countable diagrams.
Only the prescribed values of a diagram must already belong to the family. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {X Y Z V W J F H D U C L R v r : M.obj}

theorem rel_dom {a b : M.obj} {p : M.obj → M.obj → Prop} (h : M.Rel X Y r p)
    (e : M.atPair r a b) : M.mem a X ∧ M.mem b Y := by
  obtain ⟨x,y,hx,hy,eq⟩ := h.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  exact ⟨hx,hy⟩

def Values (N : ZFCModel.{u}) (v U : N.obj) :=
  ∀ i x, N.atPair v i x → N.mem x U

structure Closed (P : GroupCode M) (X Y U : M.obj) : Prop where
  pairs : M.Product M.omega M.omega X
  triples : M.Product X M.omega Y
  inside : M.sub U P.carrier
  small : M.AtMost U M.K
  copy : ∀ L R C v, M.sub L Y → M.sub R X → M.Map v M.omega P.carrier →
    Fits M P.mul M.K L R C v → M.AtMost C M.omega → Values M C U →
    ∃ w, M.Map w M.omega P.carrier ∧ Fits M P.mul M.K L R C w ∧ Values M w U

theorem value_set (hc : M.AtMost C M.omega) (hu : Values M C U) :
    ∃ S, M.sub S U ∧ M.AtMost S M.omega ∧ Values M C S := by
  obtain ⟨S,hS⟩ := M.cut U (M.env C) (fun s => ∃ i, M.atPair (s 1) i (s 0)) (by sets16410)
  refine ⟨S,fun _ h => ((hS _).mp h).1,?_,fun i x e => (hS _).mpr ⟨hu _ _ e,i,e⟩⟩
  obtain ⟨t,ht⟩ := M.relate S C (M.env C)
    (fun s => ∃ i, s 1 = M.ordered i (s 0)) (by sets16410)
  apply trans (M := M) _ hc
  apply disjoint_codes ht
  · intro z hz
    obtain ⟨i,hi⟩ := ((hS _).mp hz).2
    exact ⟨_,hi,i,rfl⟩
  · rintro _ _ p _ _ _ ⟨i,hi⟩ ⟨j,hj⟩
    exact (ordered_inj (M := M) (hi.symm.trans hj)).2

theorem closed_actions (P : GroupCode M) (hc : M.Equinum (M.power M.omega) M.K) :
    ∃ X Y U, Closed P X Y U := by
  obtain ⟨X,hX⟩ := M.cartesian M.omega M.omega
  obtain ⟨Y,hY⟩ := M.cartesian X M.omega
  obtain ⟨J,hJ⟩ := M.cartesian (M.power Y) (M.power X)
  obtain ⟨W,hW⟩ := M.cartesian M.omega P.carrier
  have hi := M.laws.K_spec.1
  have lo := M.refl_bound M.omega
  have lx := prod_le (M := M) (omega_inf M) hX lo lo
  have ly := prod_le (M := M) (omega_inf M) hY lx lo
  have lk := small_of_equinum (M := M) hc
  have lj := prod_le (M := M) hi hJ (trans (M := M) (power_mono (M := M) ly) lk)
    (trans (M := M) (power_mono (M := M) lx) lk)
  obtain ⟨D,H,F,h⟩ := choose_book P J W
  obtain ⟨t,ht⟩ := M.relate (M.power P.carrier) P.carrier (push H (M.env M.omega))
    (fun s => Step M (s 2) (s 3) (s 0) (s 1)) (by unfold Step; sets16410)
  change M.Rel (M.power P.carrier) P.carrier t (Step M H M.omega) at ht
  obtain ⟨r,U,hr,hu⟩ := build_hull (M := M) M.laws.omegaOne_spec.1.1 hi
    (sub_bound (M := M) (hi.1.1.1 _ (one_lt_K M)))
    (fun _ ha hs _ hb => h.step_size hW lj (continuum_power (M := M) hc) ht ha hs hb)
  refine ⟨X,Y,U,hX,hY,hr.prefixAll.sub,hu,?_⟩
  intro L R C v hl hh hv fit count vals
  have cw : M.sub C W := fun _ e =>
    (M.laws.power_spec _ _).mp (graph_subset hW hv) _ (fit.1 _ e)
  obtain ⟨hd,q⟩ := h.codes L R C v ((hJ _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr hl,
    (M.laws.power_spec _ _).mpr hh,rfl⟩) cw hv fit
  obtain ⟨S,hs,ls,vs⟩ := value_set (M := M) count vals
  obtain ⟨A,ha,le,step⟩ := hr.countable hs ls
  have m := (h.graphs _).mp (h.chosen.2 _ hd).1
  refine ⟨_,m,q,?_⟩
  intro i z e
  have hz := (pair_domain m e).2
  exact step _ hz ((ht.2 _ _ ((M.laws.power_spec _ _).mpr ha) hz).mpr
    ⟨_,_,C,_,_,rfl,count,fun _ _ a => le _ (vs _ _ a),(h.chosen.2 _ hd).2,e⟩)

end IU16410.Spectrum
