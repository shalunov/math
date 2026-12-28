import IU11121RowsAllRanks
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

theorem positive_image (std : StandardApp V)
    (law : Data V K X b c g μ) (streams : Data V V.omega Y e t u ν)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    (rank : Ranks V Y e ν l) (unit : OpenUnit V (V.app ν Y) i)
    (prod : ProdSet V.toSets i i S)
    (dist : Distribution V X b μ z S d ρ) (raw : SquareRead V X p q l z)
    (sub : V.sub A X) (big : IU11122.NoNullHull V b μ A) :
    ∃ H, V.sub H S ∧ IU11122.NoNullHull V d ρ H ∧
      ∀ x y, V.atPair H x y → ∃ w, V.mem w A ∧ Recurrent V (V.app p w) ∧
        Recurrent V (V.app q w) ∧ V.app l (V.app p w) = x ∧ V.app l (V.app q w) = y := by
  obtain ⟨U,mu,zu,recur⟩ := both_recurring std law streams left right
  obtain ⟨H,rd⟩ := V.cut S (push A (push U (V.env z)))
    (fun s => ∃ w, V.mem w (s 1) ∧ ¬ V.mem w (s 2) ∧ V.app (s 3) w = s 0)
    (by solveTree11121 std)
  refine ⟨H,fun _ m => ((rd _).mp m).1,?_,?_⟩
  · rintro ⟨E,me,zero,cov⟩
    obtain ⟨T,mt,pre,eq⟩ := dist.2 _ me
    obtain ⟨R,_,un⟩ := event_cup law.alg mu mt
    obtain ⟨mr,zr⟩ := IU11121.Spectra.null_cup law.probability mu mt zu (eq.symm.trans zero) un
    refine big ⟨R,mr,zr,?_⟩
    intro w mw
    have wx := sub _ mw
    rw [un]
    refine or_iff_not_imp_left.mpr ?_
    intro no
    obtain ⟨rx,ry⟩ := recur _ wx no
    refine (pre _).mpr ⟨wx,cov _ ((rd _).mpr ⟨?_,w,mw,no,rfl⟩)⟩
    rw [raw.2 _ wx]
    exact (prod_mem prod).mpr ⟨(unit _).mpr (rank_inside streams rank rx),
      (unit _).mpr (rank_inside streams rank ry)⟩
  intro x y m
  obtain ⟨_,w,mw,no,eq⟩ := (rd _).mp m
  obtain ⟨rx,ry⟩ := recur _ (sub _ mw) no
  change V.app z w = V.ordered x y at eq
  rw [raw.2 _ (sub _ mw)] at eq
  exact ⟨w,mw,rx,ry,ordered_inj (M:=V) eq⟩

theorem positive_reading (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega K)
    (law : Data V K X b c g μ) (streams : Data V V.omega Y e t u ν)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    (rank : Ranks V Y e ν l) (unit : OpenUnit V (V.app ν Y) i)
    (lb : Leb V.toSets i B v) (prod : Product V.toSets i B i B S d)
    (dist : Distribution V X b μ z S d ρ) (raw : SquareRead V X p q l z)
    (reader : Meas V.toSets i B Y e f)
    (back : ∀ w, Recurrent V w → V.app f (V.app l w) = w)
    (clip : Meas V.toSets Y e i B C)
    (ec : ∀ y, V.mem y Y → V.mem (V.app l y) i → V.app C y = V.app l y)
    (read : StreamReading V X b μ Y e p q) : PositiveReading V i B S d ρ := by
  intro F mf
  obtain ⟨a,ma,ea⟩ := rank_section streams rank unit
  obtain ⟨j,mj,ej⟩ := IU11122.compose_internal clip.1 mf
  obtain ⟨h,mh,eh⟩ := IU11122.compose_internal mj ma
  obtain ⟨A,T,sub,fn,big,mt,hit⟩ := read h mh
  obtain ⟨H,hs,bh,im⟩ := positive_image std law streams left right rank unit prod.1 dist raw sub big
  obtain ⟨r,mr,wr⟩ := read_pair std sq streams.alg law.alg lb prod reader
  obtain ⟨J₀,mr',et⟩ := measurable_follow mr mt
  obtain ⟨D₀,md,ed⟩ := measurable_follow mr' clip
  refine ⟨H,D₀,hs,?_,bh,md,?_⟩
  · intro x y w xy xw
    obtain ⟨s,ms,rs,_,xs,ys⟩ := im _ _ xy
    obtain ⟨r',m,rr,_,xr,yr⟩ := im _ _ xw
    have eq := rank_injective streams rank rs rr (xs.trans xr.symm)
    exact ys.symm.trans ((congrArg _ (fn _ _ ms m eq)).trans yr)
  intro x y xy
  obtain ⟨w,mw,rx,ry,rfl,rfl⟩ := im _ _ xy
  have wx := sub _ mw
  have m := hs _ xy
  have sx := (streams.alg.1 _).mpr rx.1
  have ix := (unit _).mpr (rank_inside streams rank rx)
  have iy := (unit _).mpr (rank_inside streams rank ry)
  have we := wr _ _ ix iy
  rw [back _ rx,back _ ry] at we
  have eq := weave_equal sq law.alg.1 left right (mr.1.2 _ m).1 wx we
  rw [ed _ m,et _ m,eq,← hit _ mw,eh _ sx,ej _ sx,ec _ sx ix]
  have mF := (mf.2 _ ix).1
  rw [ec _ (ma.2 _ mF).1 (by rw [ea _ mF];exact mF),ea _ mF]

end
end IU11121.Spectra.FreshRows
