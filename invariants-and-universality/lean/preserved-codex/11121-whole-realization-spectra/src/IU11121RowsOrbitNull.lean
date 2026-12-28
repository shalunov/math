import IU11121RowsOrbitalTrace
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

theorem swap_exception (law : Data V V.omega Y c d g ν)
    (mp : V.Map p X Y) (mq : V.Map q X Y) (sub : V.sub A X)
    (an : AxisNull V Y c ν p q A) (mf : Meas V.toSets Y c Y c f)
    (ls : Lens V V.omega Y V.omega Y h s)
    (inv : ∀ x, V.mem x Y → V.app s (V.app s x) = x) :
    ∃ B, V.mem B c ∧ V.app ν B = V.empty ∧ ∀ w, V.mem w A →
      V.app s (V.app q w) = V.app f (V.app s (V.app p w)) → V.mem (V.app s (V.app p w)) B := by
  have ms := ls.meas law law
  obtain ⟨u,mu,eu⟩ := measurable_follow ms mf
  obtain ⟨t,mt,et⟩ := measurable_follow mu ms
  obtain ⟨C,mc,z,cover⟩ := an _ mt
  obtain ⟨B,mb,pre,e,_⟩ := ls.law_readout law law mc
  refine ⟨B,mb,e.trans z,?_⟩
  intro w mw hit
  have x := (mp.2 _ (sub _ mw)).1
  have y := (mq.2 _ (sub _ mw)).1
  refine (pre _).mpr ⟨(ms.1.2 _ x).1,?_⟩
  rw [inv _ x]
  apply cover _ mw
  rw [et _ x,eu _ x,← hit,inv _ y]

theorem orbit_null (std : StandardApp V) (law : Data V V.omega Y c d g ν)
    (mp : V.Map p X Y) (mq : V.Map q X Y) (sub : V.sub A X)
    (st : SwapStreams V Y F L) (orb : MoveOrbit V X p q L A H)
    (an : AxisNull V Y c ν p q A) : AxisNull V Y c ν p q H := by
  intro f mf
  obtain ⟨r,rd⟩ := V.relate V.omega c
    (push ν (push V.empty (push A (push L (push q (push f (V.env p)))))))
    (fun z => V.app (z 2) (z 1) = z 3 ∧ ∀ w, V.mem w (z 4) →
      V.app (V.app (z 5) (z 0)) (V.app (z 6) w) =
        V.app (z 7) (V.app (V.app (z 5) (z 0)) (V.app (z 8) w)) →
      V.mem (V.app (V.app (z 5) (z 0)) (V.app (z 8) w)) (z 1)) (by solveTree11121 std)
  obtain ⟨u,mu,ev⟩ := select rd (fun _ mn =>
    swap_exception law mp mq sub an mf (st.2 _ mn).1 (st.2 _ mn).2)
  obtain ⟨B,ub⟩ := V.cut Y (push V.omega (V.env u))
    (fun z => ∃ n, V.mem n (z 1) ∧ V.mem (z 0) (V.app (z 2) n)) (by solveTree11121 std)
  have un : UnionSeq V.toSets u B := by
    intro y
    exact (ub _).trans (and_iff_right_of_imp fun ⟨_,mn,m⟩ => law.sub (mu.2 _ mn).1 _ m)
  obtain ⟨mb,z⟩ := null_sequence law.probability mu (fun _ m => (ev _ m).1) un
  refine ⟨B,mb,z,?_⟩
  intro w mw hit
  obtain ⟨_,n,x,mn,mx,e₁,e₂⟩ := (orb _).mp mw
  rw [e₁,e₂] at hit
  rw [e₁]
  exact (un _).mpr ⟨n,mn,(ev _ mn).2 _ mx hit⟩

theorem full_conflict (pr : Probability V.toSets Y c ν) (mb : V.mem B c)
    (nil : V.app ν B = V.empty) : ∃ E, IU11121.Positive V.toSets c ν E ∧ Diff V.toSets Y B E := by
  obtain ⟨E,df⟩ := difference V.laws Y B
  have me := pr.1.2.2.1 _ _ _ pr.1.2.1 mb df
  refine ⟨E,⟨me,?_⟩,df⟩
  intro z
  apply probability_full pr
  refine (IU11121.Spectra.null_cup pr mb me nil z ?_).2
  intro y
  rw [df]
  exact ⟨fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩,
    fun h => h.elim (event_subset pr.1 mb _) And.left⟩

theorem axis_null_hull (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega J)
    (law : Data V J X b c g μ) (stream : Data V V.omega Y d e t ν)
    (left : Axis V J X Y V.empty p) (right : Axis V J X Y V.one q)
    (graphs : FullGraphs V X b μ Y d ν p q)
    (sub : V.sub A X) (an : AxisNull V Y d ν p q A) :
    ∃ S, V.mem S b ∧ V.app μ S = V.empty ∧ V.sub A S := by
  by_contra big
  obtain ⟨F,L,H,st,orb,hx,full⟩ := full_orbit std sq law stream.alg.1 left right sub big
  obtain ⟨_,lp,_⟩ := left
  obtain ⟨_,lq,_⟩ := right
  obtain ⟨f,mf,hit⟩ := graphs H hx full
  obtain ⟨B,mb,z,cov⟩ := orbit_null std stream lp.mp lq.mp sub st orb an _ mf
  obtain ⟨E,pe,df⟩ := full_conflict stream.probability mb z
  obtain ⟨w,mw,m,e₀⟩ := hit _ pe
  exact ((df _).mp m).2 (cov _ mw e₀)

end
end IU11121.Spectra.FreshRows
