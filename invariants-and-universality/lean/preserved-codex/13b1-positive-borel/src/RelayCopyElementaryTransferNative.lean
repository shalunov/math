import RelayCopySimultaneousFactorsNative
import RelayCopiedMapRosterNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- Read a coded composite by internal assignments in the two charts. -/
theorem actual_coded_composite_elementary {X Y Z f g h : M.obj}
    (a : Elementary M X Y f) (b : Elementary M Y Z g) (m : M.Map h X Z)
    (read : ∀ x, M.mem x X → M.app h x = M.app g (M.app f x)) :
    Elementary M X Z h := by
  refine ⟨m,?_,?_⟩
  · intro x y xx yy eq
    rw [read _ xx,read _ yy] at eq
    exact a.2.1 _ _ xx yy (b.2.1 _ _ (a.1.2 _ xx).1 (a.1.2 _ yy).1 eq)
  · intro n nw U W cu cw D E least s t su tw fit
    obtain ⟨V,cv⟩ := M.map_space n Y
    obtain ⟨F,_,df,_,fe⟩ := CopyTable.aligned_of_least cu cv cw least
    have sm := (cu _).mp su
    obtain ⟨R,r⟩ := M.relate n Y (push s (M.env f))
      (fun q => ∃ x, M.atPair (q 2) (q 0) x ∧ M.atPair (q 3) x (q 1)) (by sets16410)
    change M.Rel n Y R (fun i y => ∃ x, M.atPair s i x ∧ M.atPair f x y) at r
    obtain ⟨u,um,ur⟩ := select r (by
      intro i ii
      have x := sm.2 _ ii
      exact ⟨_,(a.1.2 _ x.1).1,_,x.2,(a.1.2 _ x.1).2⟩)
    have uv := (cv _).mpr um
    have first (i : M.obj) (ii : M.mem i n) : M.app u i = M.app f (M.app s i) := by
      obtain ⟨x,sx,fy⟩ := ur _ ii
      exact (map_at a.1 fy).symm.trans (congrArg (M.app f) (map_at sm sx).symm)
    refine (a.2.2 _ nw _ _ cu cv _ _ df _ _ su uv first).trans
      (b.2.2 _ nw _ _ cv cw _ _ fe _ _ uv tw ?_)
    intro i ii
    rw [first _ ii,fit _ ii,read _ (sm.2 _ ii).1]

/-- A single internal map is elementary if every internal finite assignment
lifts to a chart on which both of its readings are elementary. The two-entry
case also proves injectivity, without an injectivity assumption on the map. -/
theorem actual_elementary_from_mounted_assignments {T Q k : M.obj}
    (km : M.Map k T Q)
    (lift : ∀ n s, M.mem n M.omega → M.Map s n T →
      ∃ X f g u, Elementary M X T f ∧ Elementary M X Q g ∧ M.Map u n X ∧
        ∀ i, M.mem i n → M.app s i = M.app f (M.app u i) ∧
          M.app k (M.app s i) = M.app g (M.app u i)) :
    Elementary M T Q k := by
  refine ⟨km,?_,?_⟩
  · intro x y xx yy eq
    obtain ⟨s,sm,sr,_⟩ := Emb.triple (Emb.num M 2) xx yy xx
    obtain ⟨X,f,g,u,_,ge,um,ev⟩ := lift _ _ (Emb.num_mem M 2) sm
    have i := Emb.num_lt M (show 0 < 2 by decide)
    have j := Emb.num_lt M (show 1 < 2 by decide)
    have sx : M.app s (Emb.num M 0) = x := sr _ i
    have sy : M.app s (Emb.num M 1) = y := sr _ j
    obtain ⟨ex,kx⟩ := ev _ i
    obtain ⟨ey,ky⟩ := ev _ j
    rw [sx] at ex kx
    rw [sy] at ey ky
    have same := ge.2.1 _ _ (um.2 _ i).1 (um.2 _ j).1 (kx.symm.trans (eq.trans ky))
    exact ex.trans ((congrArg (M.app f) same).trans ey.symm)
  · intro n nw U W cu cw D E least s t su tw fit
    obtain ⟨X,f,g,u,fe,ge,um,ev⟩ := lift _ _ nw ((cu _).mp su)
    obtain ⟨V,cv⟩ := M.map_space n X
    obtain ⟨F,_,_,fd,fw⟩ := CopyTable.aligned_of_least cu cv cw least
    have uv := (cv _).mpr um
    have left := fe.2.2 _ nw _ _ cv cu _ _ fd _ _ uv su (fun i ii => (ev i ii).1)
    have right := ge.2.2 _ nw _ _ cv cw _ _ fw _ _ uv tw
      (fun i ii => (fit _ ii).trans (ev _ ii).2)
    exact left.symm.trans right

theorem actual_copied_elementary_roster {I N B F G A Q : M.obj} {X Y : M.obj → M.obj}
    (nm : M.Map N I F) (bm : M.Map B I G)
    (bd : ∀ i, M.mem i I → M.sub (X i) A)
    (src : ∀ i, M.mem i I → Elementary M (X i) (Y i) (M.app N i))
    (dst : ∀ i, M.mem i I → Elementary M (Y i) Q (M.app B i)) :
    ∃ V C, M.Map C I V ∧ ∀ i, M.mem i I →
      Elementary M (X i) Q (M.app C i) ∧
      ∀ x, M.mem x (X i) → M.app (M.app C i) x = M.app (M.app B i) (M.app (M.app N i) x) := by
  obtain ⟨V,C,cm,ev⟩ := actual_copied_map_roster (X := X) (Y := Y) nm bm bd
    (fun i ii => (src i ii).1) (fun i ii => (dst i ii).1)
  exact ⟨V,C,cm,fun i ii =>
    ⟨actual_coded_composite_elementary (src i ii) (dst i ii) (ev i ii).1 (ev i ii).2,
      (ev i ii).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
