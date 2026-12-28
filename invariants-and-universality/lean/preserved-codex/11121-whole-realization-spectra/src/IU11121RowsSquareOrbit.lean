import IU11121RowsSquareMove
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem move_outer (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega J)
    (law : Data V J X b c g μ) (sub : V.sub A X) (big : IU11122.NoNullHull V b μ A)
    (ls : ∀ n, V.mem n V.omega → BlockSwap V n (V.app F n))
    (pos : IU11121.Positive V.toSets b μ B) :
    ∃ n h p w, V.mem n V.omega ∧ Lens V J X J X h p ∧ Parallel V (V.app F n) h ∧
      V.mem w A ∧ V.mem (V.app p w) B := by
  obtain ⟨S,ms,_,inc,ess⟩ := essential_region law.probability law.probability.1.2.1 A
  have ps : IU11121.Positive V.toSets b μ S :=
    ⟨ms,fun e => big ⟨S,ms,e,fun _ m => inc _ (sub _ m) m⟩⟩
  obtain ⟨U,T,fu,ft,mv⟩ := moving_lens law ps pos
  obtain ⟨i,ub⟩ := block_bound sq fu
  obtain ⟨j,tb⟩ := block_bound sq ft
  let n := i+j
  have bs := ls n.val n.num
  obtain ⟨h,p,lp,par⟩ := parallel_lens law.alg.1 sq bs.1 bs.inject
  obtain ⟨f,mf,inj,shift⟩ := shift_stream std n
  obtain ⟨k,q,lq,par'⟩ := parallel_lens law.alg.1 sq mf inj
  have away : Away V k J U := by
    intro z mz
    obtain ⟨a,d,ma,md,rfl⟩ := (sq _).mp mz
    let s : Iℕ V := ⟨d,md⟩
    rw [par' _ _ ma md,show V.app f d = (s+n).val from shift s]
    intro m
    have lt : s+n < i := ProductSpace.N.lt.mpr (ub _ _ m)
    exact lt.not_ge ((le_add_of_nonneg_right (ProductSpace.N.nonneg j)).trans
      (le_add_of_nonneg_left (ProductSpace.N.nonneg _)))
  have same : ∀ z, V.mem z T → V.app h z = V.app k z := by
    intro z mz
    obtain ⟨a,d,ma,md,rfl⟩ := (sq _).mp (ft.1 _ mz)
    let s : Iℕ V := ⟨d,md⟩
    have dn : V.mem d n.val := ProductSpace.N.sub.mp
      (show j ≤ n from le_add_of_nonneg_left (ProductSpace.N.nonneg _)) _ (tb _ _ mz)
    rw [par _ _ ma md,par' _ _ ma md,show V.app f d = (s+n).val from shift s,
      show V.app (V.app F n.val) d = (s+n).val from (add_iff (A:=s) (B:=n)).mp (bs.2.2 d dn)]
  obtain ⟨D₀,pd,ds,hit⟩ := mv _ _ _ _ lp lq away same
  by_contra no
  exact pd.2 (ess _ pd.1 ds (fun w m ma => no ⟨_,_,_,w,n.num,lp,par,ma,hit _ m⟩))

def SwapStreams (V : ZFCModel.{0}) (Y F L : V.obj) :=
  (∃ Z, V.Map L V.omega Z) ∧ ∀ n, V.mem n V.omega →
    Lens V V.omega Y V.omega Y (V.app F n) (V.app L n) ∧
    ∀ x, V.mem x Y → V.app (V.app L n) (V.app (V.app L n) x) = x

theorem swap_streams (std : StandardApp V) (sy : Space V V.omega Y)
    (ls : ∀ n, V.mem n V.omega → BlockSwap V n (V.app F n)) : ∃ L, SwapStreams V Y F L := by
  obtain ⟨Z,zm⟩ := V.map_space Y Y
  obtain ⟨r,rd⟩ := V.relate V.omega Z (push Y (push V.omega (V.env F)))
    (fun z => View V (z 2) (z 3) (V.app (z 4) (z 0)) (z 1))
    (by unfold View; solveTree11121 std)
  obtain ⟨L,ml,ev⟩ := select rd (by
    intro i mi
    obtain ⟨p,mp,vp⟩ := project_map sy sy (ls _ mi).1
    exact ⟨p,(zm _).mpr mp,vp⟩)
  refine ⟨L,⟨Z,ml⟩,?_⟩
  intro n mn
  have bs := ls _ mn
  have ln : Lens V V.omega Y V.omega Y (V.app F n) (V.app L n) :=
    ⟨bs.1,bs.inject,(zm _).mp (ml.2 _ mn).1,ev _ mn⟩
  refine ⟨ln,?_⟩
  intro x mx
  have m := (ln.mp.2 _ mx).1
  apply V.map_ext ((sy _).mp (ln.mp.2 _ m).1) ((sy _).mp mx)
  intro i mi
  rw [ln.view _ m i mi,ln.view _ mx _ (bs.1.2 _ mi).1,bs.2.1 _ mi]

end
end IU11121.Spectra.FreshRows
