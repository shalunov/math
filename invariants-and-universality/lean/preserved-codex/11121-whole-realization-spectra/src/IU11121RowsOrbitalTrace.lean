import IU11121RowsSquareOrbit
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

theorem moved_axis (sq : ProdSet V.toSets V.two V.omega J)
    (sy : Space V V.omega Y) (ax : Axis V J X Y v r)
    (ln : Lens V J X J X h p) (par : Parallel V f h) (ms : Lens V V.omega Y V.omega Y f s)
    (mw : V.mem w X) : V.app r (V.app p w) = V.app s (V.app r w) := by
  obtain ⟨k,l,eq⟩ := ax
  have mx := (ln.mp.2 _ mw).1
  have my := (l.mp.2 _ mw).1
  apply V.map_ext ((sy _).mp (l.mp.2 _ mx).1) ((sy _).mp (ms.mp.2 _ my).1)
  intro n mn
  have m := (l.mh.2 _ mn).1
  have e := (ms.mh.2 _ mn).1
  have mv := m
  rw [eq _ mn,prod_mem sq] at mv
  rw [l.view _ mx _ mn,ln.view _ mw _ m,ms.view _ my _ mn,l.view _ mw _ e,
    eq _ mn,par _ _ mv.1 mn,eq _ e]

def MoveOrbit (V : ZFCModel.{0}) (X p q L A H : V.obj) :=
  ∀ z, V.mem z H ↔ V.mem z X ∧ ∃ n w, V.mem n V.omega ∧ V.mem w A ∧
    V.app p z = V.app (V.app L n) (V.app p w) ∧
    V.app q z = V.app (V.app L n) (V.app q w)

theorem full_orbit (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega J)
    (law : Data V J X b c g μ) (sy : Space V V.omega Y)
    (left : Axis V J X Y V.empty p) (right : Axis V J X Y V.one q)
    (sub : V.sub A X) (big : IU11122.NoNullHull V b μ A) :
    ∃ F L H, SwapStreams V Y F L ∧ MoveOrbit V X p q L A H ∧
      V.sub H X ∧ MeetsPositive V b μ H := by
  obtain ⟨F,_,_,ls⟩ := swap_list std
  obtain ⟨L,st⟩ := swap_streams std sy ls
  obtain ⟨H,rd⟩ := V.cut X (push V.omega (push A (push p (push q (V.env L)))))
    (fun z => ∃ n w, V.mem n (z 1) ∧ V.mem w (z 2) ∧
      V.app (z 3) (z 0) = V.app (V.app (z 5) n) (V.app (z 3) w) ∧
      V.app (z 4) (z 0) = V.app (V.app (z 5) n) (V.app (z 4) w)) (by solveTree11121 std)
  have orb : MoveOrbit V X p q L A H := rd
  refine ⟨F,L,H,st,orb,fun _ m => ((orb _).mp m).1,?_⟩
  intro B pos
  obtain ⟨n,h,r,w,mn,ln,par,mw,hit⟩ := move_outer std sq law sub big ls pos
  have m := sub _ mw
  have s := (st.2 _ mn).1
  exact ⟨_,hit,(orb _).mpr ⟨(ln.mp.2 _ m).1,n,w,mn,mw,
    moved_axis sq sy left ln par s m,moved_axis sq sy right ln par s m⟩⟩

def FullGraphs (V : ZFCModel.{0}) (X b μ Y c ν p q : V.obj) :=
  ∀ H, V.sub H X → MeetsPositive V b μ H → ∃ f, Meas V.toSets Y c Y c f ∧
    ∀ B, IU11121.Positive V.toSets c ν B →
      ∃ w, V.mem w H ∧ V.mem (V.app p w) B ∧ V.app q w = V.app f (V.app p w)

def AxisNull (V : ZFCModel.{0}) (Y c ν p q A : V.obj) :=
  ∀ f, Meas V.toSets Y c Y c f →
    ∃ B, V.mem B c ∧ V.app ν B = V.empty ∧
      ∀ w, V.mem w A → V.app q w = V.app f (V.app p w) → V.mem (V.app p w) B

end
end IU11121.Spectra.FreshRows
