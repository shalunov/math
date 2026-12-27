import IU13B1Chain
import IU13B1MeasureRows
import IU13B2InternalTransfinite

namespace IU13B1.Names
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)

theorem bound_rows (o : OrderOn M A.carrier A.edges)
    (cc : Bank13B2.chain M A.carrier A.edges)
    (hg : Meets M A.carrier A.edges (fun p => p ∈ G)) (R : (extension A g).obj) :
    ∃ B, M.Map B M.omegaTwo M.omegaTwo ∧
      ∀ i, M.mem i M.omegaTwo →
        (∃ z, (extension A g).mem z (check A g M.omegaTwo) ∧
            (extension A g).atPair R (check A g i) z) →
        ∃ x, M.mem x (M.app B i) ∧ (extension A g).atPair R (check A g i) (check A g x) := by
  obtain ⟨_,_,D,d⟩ := MeasureRows.rows A g R M.omegaTwo M.omegaTwo
  obtain ⟨B,m,t⟩ := Reflection.ground_bounds o cc D
  refine ⟨B,m,?_⟩
  rintro i hi ⟨z,hz,j⟩
  obtain ⟨v,hv,rfl⟩ := (old_members A g _ _).mp hz
  obtain ⟨p,hp,u⟩ := (d i hi v hv).mp j
  obtain ⟨x,hx,w⟩ := t _ hg i hi ⟨p,hp,_,v,rfl,hv,u⟩
  exact ⟨x,hx,(d _ hi _ (M.laws.omegaTwo_spec.1.1.1 _ (m.2 _ hi).1 _ hx)).mpr w⟩

/-- Unboundedness and closure are interpreted in the *quotient*, so
clubs added by forcing are covered by the argument. -/
theorem stationarity (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    (k : e.j M.omegaTwo = (extension A g).omegaTwo)
    (o : OrderOn M A.carrier A.edges) (cc : Bank13B2.chain M A.carrier A.edges)
    (hg : Meets M A.carrier A.edges (fun p => p ∈ G))
    {S : M.obj} (s : Reflection.Stationary M S) :
    Reflection.Stationary (extension A g) (e.j S) := by
  let E := extension A g
  have top {i} (hi : M.mem i M.omegaTwo) : E.mem (check A g i) E.omegaTwo := by
    rw [← k,← same]
    exact (e.mem _ _).mpr hi
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hy
    rw [same]
    exact top (s.1 _ ha)
  intro C club
  obtain ⟨R,t⟩ := E.relate E.omegaTwo E.omegaTwo (E.env C)
    (fun u => E.mem (u 1) (u 2) ∧ E.mem (u 0) (u 1)) (by int16410)
  change E.Rel E.omegaTwo E.omegaTwo R (fun x y => E.mem y C ∧ E.mem x y) at t
  obtain ⟨B,m,u⟩ := bound_rows A g o cc hg R
  have hit (i) (hi : M.mem i M.omegaTwo) :
      ∃ x, M.mem x (M.app B i) ∧ E.mem (check A g x) C ∧ M.mem i x := by
    obtain ⟨y,hy,iy⟩ := club.unb _ (top hi)
    have yt := club.sub _ hy
    have wk : check A g M.omegaTwo = E.omegaTwo := (same _).symm.trans k
    obtain ⟨x,hx,r⟩ := u i hi ⟨y,wk.symm ▸ yt,(t.2 _ _ (top hi) yt).mpr ⟨hy,iy⟩⟩
    obtain ⟨l,j⟩ := (t.2 _ _ (top hi)
      (top (M.laws.omegaTwo_spec.1.1.1 _ (m.2 _ hi).1 _ hx))).mp r
    exact ⟨x,hx,l,(old_iff A g _ _).mp j⟩
  obtain ⟨T,c,t₀⟩ := Reflection.tail_club M.laws.omegaTwo_spec.2.1
  obtain ⟨X,v,sub,closed⟩ := joint_club c m
  obtain ⟨a,ha,w⟩ := s.2 X v
  have a₂ := s.1 _ ha
  refine ⟨e.j a,(e.mem _ _).mpr ha,club.closed _ (k ▸ (e.mem _ _).mpr a₂) ?_⟩
  refine ⟨⟨_,(e.mem _ _).mpr (t₀ _ (sub _ w))⟩,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hz
  have i₂ := M.laws.omegaTwo_spec.1.1.1 _ a₂ _ hi
  obtain ⟨x,hx,l,ix⟩ := hit _ i₂
  have xa := (ord_mem M.laws.omegaTwo_spec.1.1 a₂).1 _ (closed _ w _ _ hi (m.2 _ i₂).2) _ hx
  rw [← same] at l
  exact ⟨_,l,(e.mem _ _).mpr xa,(e.mem _ _).mpr ix⟩

end IU13B1.Names
