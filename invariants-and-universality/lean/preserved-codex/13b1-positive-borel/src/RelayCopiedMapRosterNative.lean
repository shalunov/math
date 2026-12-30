import IU13B1Elementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- Graph reading for the pointwise composite of two internally coded rosters. -/
def CopyCompositeRow (M : ZFCModel.{0}) (N B i c : M.obj) :=
  ∃ n b, M.atPair N i n ∧ M.atPair B i b ∧
    ∀ x y, M.atPair c x y ↔ ∃ u, M.atPair n x u ∧ M.atPair b u y

/-- No external sequence of choices is needed. The graphs N and B alone
define a roster of composites in M, even if stage carriers vary. -/
theorem actual_copied_map_roster {I N B F G A Q : M.obj}
    {X Y : M.obj → M.obj}
    (nm : M.Map N I F) (bm : M.Map B I G)
    (bd : ∀ i, M.mem i I → M.sub (X i) A)
    (src : ∀ i, M.mem i I → M.Map (M.app N i) (X i) (Y i))
    (dst : ∀ i, M.mem i I → M.Map (M.app B i) (Y i) Q) :
    ∃ V C, M.Map C I V ∧ ∀ i, M.mem i I →
      M.Map (M.app C i) (X i) Q ∧
      ∀ x, M.mem x (X i) → M.app (M.app C i) x = M.app (M.app B i) (M.app (M.app N i) x) := by
  obtain ⟨D,dd⟩ := M.cartesian A Q
  obtain ⟨R,rr⟩ := M.relate I (M.power D) (push N (M.env B))
    (fun t => CopyCompositeRow M (t 2) (t 3) (t 0) (t 1))
    (by unfold CopyCompositeRow; sets16410)
  change M.Rel I (M.power D) R (CopyCompositeRow M N B) at rr
  have live (i : M.obj) (ii : M.mem i I) :
      ∃ c, M.mem c (M.power D) ∧ CopyCompositeRow M N B i c := by
    let a := src _ ii
    let b := dst _ ii
    obtain ⟨c,r⟩ := M.relate (X i) Q (push (M.app N i) (M.env (M.app B i)))
      (fun t => ∃ u, M.atPair (t 2) (t 0) u ∧ M.atPair (t 3) u (t 1)) (by sets16410)
    change M.Rel (X i) Q c
      (fun x y => ∃ u, M.atPair (M.app N i) x u ∧ M.atPair (M.app B i) u y) at r
    refine ⟨c,(M.laws.power_spec _ _).mpr ?_,_,_,(nm.2 _ ii).2,(bm.2 _ ii).2,?_⟩
    · intro z zc
      obtain ⟨x,y,xx,yy,e⟩ := r.1 _ zc
      exact (dd _).mpr ⟨x,y,bd _ ii _ xx,yy,e⟩
    · intro x y
      constructor
      · intro xy
        obtain ⟨x',y',xx,yy,e⟩ := r.1 _ xy
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
        exact (r.2 _ _ xx yy).mp xy
      · rintro ⟨u,xu,uy⟩
        exact (r.2 _ _ (pair_domain a xu).1 (pair_domain b uy).2).mpr ⟨u,xu,uy⟩
  obtain ⟨C,cm,read⟩ := select rr live
  refine ⟨_,C,cm,?_⟩
  intro i ii
  obtain ⟨n,b,ni,bi,graph⟩ := read _ ii
  rw [← map_at nm ni,← map_at bm bi] at graph
  have a := src _ ii
  have b' := dst _ ii
  have pairs : M.Rel (X i) Q (M.app C i)
      (fun x y => ∃ u, M.atPair (M.app N i) x u ∧ M.atPair (M.app B i) u y) := by
    refine ⟨?_,fun x y _ _ => graph x y⟩
    intro z zz
    obtain ⟨x,y,_,_,rfl⟩ := (dd _).mp (((M.laws.power_spec _ _).mp (cm.2 _ ii).1) _ zz)
    obtain ⟨u,xu,uy⟩ := (graph _ _).mp zz
    exact ⟨_,_,(pair_domain a xu).1,(pair_domain b' uy).2,rfl⟩
  obtain ⟨m,ev⟩ := pairs.map (by
    intro x xx
    have nx := a.2 _ xx
    have bx := b'.2 _ nx.1
    refine ⟨_,bx.1,⟨_,nx.2,bx.2⟩,?_⟩
    rintro y _ ⟨u,xu,uy⟩
    exact (map_at b' uy).symm.trans (congrArg (M.app (M.app B i)) (map_at a xu).symm))
  refine ⟨m,?_⟩
  intro x xx
  obtain ⟨u,xu,uy⟩ := ev _ xx
  exact (map_at b' uy).symm.trans (congrArg (M.app (M.app B i)) (map_at a xu).symm)

end IU13B2.Dyadic.InternalTree.Loom
