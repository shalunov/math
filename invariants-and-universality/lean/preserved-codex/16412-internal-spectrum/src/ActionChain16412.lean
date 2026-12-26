import ActionSteps16412

/-! Recursion up to the model's first uncountable cardinal. Every guest has
a single internal free action taking all its values in the same small set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {X Y Z U S R f i b : M.obj}

def Completed (N : ZFCModel.{u}) (S Z R f i : N.obj) :=
  ∃ b a x y, Slice N Z R i b ∧ Prefix N Z R i a ∧ N.sub a b ∧ N.mem b S ∧
    N.atPair f i x ∧ N.atPair b x y

theorem completed_stages (hS : ∀ b, M.mem b S ↔ Admissible G P U b)
    (h : ∀ j, M.mem j i → Completed M S Z R f j) : Stages G P U Z R i := by
  intro j hj
  obtain ⟨b,a,_,_,hb,ha,le,m,_⟩ := h _ hj
  exact ⟨b,a,hb,ha,le,(hS _).mp m⟩

theorem Admissible.sub (h : Admissible G P U b) (hz : M.Product G.carrier P.carrier Z) :
    M.sub b Z := by
  obtain ⟨A,a,_,_⟩ := h
  intro p hp
  obtain ⟨x,hx,rfl⟩ := a.graph.1 _ hp
  exact (hz _).mpr ⟨_,_,a.sub.1 _ hx,(a.graph.2 _ hx).1,rfl⟩

theorem Closed.chain (h : Closed P X Y U) (s : Symmetric P)
    (hz : M.Product G.carrier P.carrier Z)
    (hS : ∀ b, M.mem b S ↔ Admissible G P U b) (hf : M.Map f M.omegaOne G.carrier) :
    ∃ R, ∀ i, M.mem i M.omegaOne → Completed M S Z R f i := by
  obtain ⟨T,ht⟩ := choose_steps M Z S f
  obtain ⟨B,hB⟩ := M.cut M.omegaOne (push S (push Z (push T (M.env f))))
    (fun t => ¬ Completed M (t 1) (t 2) (t 3) (t 4) (t 0))
    (by unfold Completed Slice Prefix; sets16410)
  change ∀ i, M.mem i B ↔ M.mem i M.omegaOne ∧ ¬ Completed M S Z T f i at hB
  refine ⟨T,?_⟩
  intro i hi
  by_contra bad
  obtain ⟨j,hj,m⟩ := M.laws.foundation B (nonempty_set (M := M) ((hB _).mpr ⟨hi,bad⟩))
  obtain ⟨hit,no⟩ := (hB _).mp hj
  have hs : Stages G P U Z T j := completed_stages (f := f) hS (fun l hl =>
    Classical.byContradiction fun e => m l hl ((hB _).mpr
      ⟨M.laws.omegaOne_spec.1.1.1 _ hit _ hl,e⟩))
  obtain ⟨r,hr⟩ := make_prefix M Z T j
  obtain ⟨b,a,le,y,ey⟩ := h.next s hs hit hr (hf.2 _ hit).1
  obtain ⟨c,hc,⟨k,t,x,z,e,sub,ex,ez⟩,step⟩ :=
    ht _ hit _ hr ⟨b,(hS _).mpr a,j,r,_,y,rfl,le,(hf.2 _ hit).2,ey⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  apply no
  refine ⟨c,r,x,z,?_,hr,sub,hc,ex,ez⟩
  intro p
  have inside := ((hS _).mp hc).sub hz
  exact ⟨fun hp => ⟨inside _ hp,(step _ (inside _ hp)).mpr hp⟩,
    fun hp => (step _ hp.1).mp hp.2⟩

theorem Closed.embed (h : Closed P X Y U) (s : Symmetric P) (G : GroupCode M)
    (le : M.AtMost G.carrier M.omegaOne) :
    ∃ r, Action G P G.carrier r ∧ Values M r U := by
  obtain ⟨f,hf,onto⟩ := onto_of_small (M := M) le ⟨_,G.unit_mem⟩
  obtain ⟨Z,hz⟩ := M.cartesian G.carrier P.carrier
  obtain ⟨S,hS⟩ := action_set (G := G) s h.inside hz
  obtain ⟨T,ht⟩ := h.chain s hz hS hf
  obtain ⟨r,hr⟩ := make_prefix M Z T M.omegaOne
  have total (x) (hx : M.mem x G.carrier) : ∃ y, M.atPair r x y := by
    obtain ⟨i,hi,rfl⟩ := onto _ hx
    obtain ⟨b,_,u,y,hb,_,_,_,e,a⟩ := ht _ hi
    rw [map_at hf e]
    exact ⟨y,(hr _).mpr ⟨((hb _).mp a).1,i,hi,((hb _).mp a).2⟩⟩
  obtain ⟨y,hy⟩ := total _ G.unit_mem
  obtain ⟨A,a,v,_⟩ := union_action
    ((completed_stages hS ht).common M.laws.omegaOne_spec.1.1 hr) ⟨_,hy⟩
  have eq : A = G.carrier := by
    apply M.laws.ext
    intro x
    refine ⟨a.sub.1 x,?_⟩
    intro hx
    obtain ⟨z,hz'⟩ := total _ hx
    exact (pair_domain a.graph hz').1
  subst A
  exact ⟨r,a,v⟩

end IU16410.Spectrum
