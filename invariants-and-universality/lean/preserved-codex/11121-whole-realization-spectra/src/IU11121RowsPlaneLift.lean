import IU11121RowsPlaneInverse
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

theorem plane_lift (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega K)
    (law : Data V K X b c g μ) (streams : Data V V.omega Y e t u ν)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    (rank : Ranks V Y e ν l) (unit : OpenUnit V (V.app ν Y) i)
    (lb : Leb V.toSets i B v) (prod : Product V.toSets i B i B S d)
    (dist : Distribution V X b μ z S d ρ) (raw : SquareRead V X p q l z)
    (reader : Meas V.toSets i B Y e f)
    (back : ∀ w, Recurrent V w → V.app f (V.app l w) = w)
    (clip : Meas V.toSets Y e i B C)
    (ec : ∀ y, V.mem y Y → V.mem (V.app l y) i → V.app C y = V.app l y)
    (rr : RankedRelation V X p q C A D) (sub : V.sub A S)
    (mn : V.mem H b) (zero : V.app μ H = V.empty) (cov : V.sub D H) :
    ∃ E, V.mem E d ∧ V.app ρ E = V.empty ∧ V.sub A E := by
  obtain ⟨r,mr,wr⟩ := read_pair std sq streams.alg law.alg lb prod reader
  obtain ⟨G,mg,eq⟩ := good_pair lb prod reader clip
  obtain ⟨L,ml,pl⟩ := mr.2 _ mn
  let E := omitE V S (omitE V G L)
  have al := sigma_field prod.2.1
  have me : V.mem E d := inO al prod.2.1.2.1 (inO al mg ml)
  refine ⟨E,me,?_,?_⟩
  · obtain ⟨T,mt,pre,val⟩ := dist.2 _ me
    obtain ⟨U,mu,zu,recur⟩ := both_recurring std law streams left right
    obtain ⟨W₀,_,un⟩ := event_cup law.alg mu mn
    obtain ⟨mw,zw⟩ := IU11121.Spectra.null_cup law.probability mu mn zu zero un
    have le : V.sub T W₀ := by
      intro w wt
      obtain ⟨wx,miss⟩ := (pre _).mp wt
      rw [un]
      by_cases bad : V.mem w U
      · exact .inl bad
      obtain ⟨rx,ry⟩ := recur _ wx bad
      have x := (unit _).mpr (rank_inside streams rank rx)
      have y := (unit _).mpr (rank_inside streams rank ry)
      have m := (prod_mem prod.1).mpr ⟨x,y⟩
      rw [raw.2 _ wx] at miss
      have hit : V.atPair G (V.app l (V.app p w)) (V.app l (V.app q w)) := by
        rw [eq _ _ x y,back _ rx,back _ ry]
        exact ⟨ec _ ((streams.alg.1 _).mpr rx.1) x,ec _ ((streams.alg.1 _).mpr ry.1) y⟩
      have b₀ := ((onO _ _ _ _).mp miss).2
      have hl := Classical.byContradiction fun n => b₀ ((onO _ _ _ _).mpr ⟨hit,n⟩)
      have k := ((pl _).mp hl).2
      have we := wr _ _ x y
      rw [back _ rx,back _ ry] at we
      rw [weave_equal sq law.alg.1 left right (mr.1.2 _ m).1 wx we] at k
      exact .inr k
    rw [val]
    exact empty_bound (V:=V) (zw ▸ law.mono mt mw le)
  intro a ma
  obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 _).mp (sub _ ma)
  have m := sub _ ma
  refine (onO _ _ _ _).mpr ⟨m,?_⟩
  intro notbad
  obtain ⟨hit,no⟩ := (onO _ _ _ _).mp notbad
  obtain ⟨ex,ey⟩ := (eq _ _ mx my).mp hit
  have a := (mr.1.2 _ m).1
  obtain ⟨px,qy⟩ := weave_axes streams.alg.1 left right (reader.1.2 _ mx).1
    (reader.1.2 _ my).1 a (wr _ _ mx my)
  refine no ((pl _).mpr ⟨m,cov _ ((rr _).mpr ⟨a,?_⟩)⟩)
  rw [px,qy,ex,ey]
  exact ma

end
end IU11121.Spectra.FreshRows
