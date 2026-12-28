import IU13BNativeMSReceivingEligible
import IU13BNativeMSLiteralFactorLift
import IU13BNativeMSOriginalReceivingEdges

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_finite_same_is_check (e : Inclusion M E) {n a b : M.obj}
    (h : same M n a b) : same E (e.j n) (e.j a) (e.j b) := by
  intro x xn
  obtain ⟨u,un,rfl⟩ := (e.members _ _).mp xn
  exact (e.mem _ _).trans ((h _ un).trans (e.mem _ _).symm)

theorem actual_earlier_candidate_is_check (e : Inclusion M E)
    {s t : M.obj} (h : EarlierWeakCandidate M s t) : EarlierWeakCandidate E (e.j s) (e.j t) := by
  obtain ⟨j,n,z,a,k,m,z',a',sKey,tKey,jk,nm,sz,sa⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,weak_stage_key_image e sKey,weak_stage_key_image e tKey,
    (e.mem _ _).mpr jk,(e.mem _ _).mpr nm,actual_finite_same_is_check e sz,
    actual_finite_same_is_check e sa⟩

/-- Reading an old ordinal-factor edge on the receiving checked graph
returns the literal original graph entry. Neither an internal numeral
nor a factor value is chosen afresh. -/
theorem actual_receiving_edge_has_original_graph_pair (e : Inclusion M E)
    {J a b f : E.obj} {J₀ I V : M.obj}
    (old : M.Map J₀ I V)
    (ba : E.mem a E.omega) (bb : E.mem b E.omega)
    (hJ : J = e.j J₀) (h : E.atPair J (E.ordered a b) f) :
    ∃ a₀ b₀ f₀, M.mem a₀ M.omega ∧ M.mem b₀ M.omega ∧
      a = e.j a₀ ∧ b = e.j b₀ ∧ f = e.j f₀ ∧ M.atPair J₀ (M.ordered a₀ b₀) f₀ := by
  subst J
  obtain ⟨a₀,aw,rfl⟩ := (e.members _ _).mp (e.natural.symm ▸ ba)
  obtain ⟨b₀,bw,rfl⟩ := (e.members _ _).mp (e.natural.symm ▸ bb)
  rw [←e.ordered] at h
  obtain ⟨p,ph,eq⟩ := (e.members _ _).mp h
  obtain ⟨x,xi,px⟩ := old.1 _ ph
  subst p
  let y := M.app J₀ x
  have pq := (e.ordered x y).symm.trans eq
  obtain ⟨px,fy⟩ := ordered_inj (M := E) pq
  have px' : x = M.ordered a₀ b₀ := e.inj _ _ px
  subst x
  have fo : M.atPair J₀ (M.ordered a₀ b₀) y := ph
  exact ⟨a₀,b₀,y,aw,bw,rfl,rfl,fy.symm,fo⟩

end IU13B1.NativeProjection
