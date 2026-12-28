import IU11121RowsReflectedTrace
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

theorem first_bit_pos (law : Data V V.omega Y b c g μ) (mv : V.mem v V.two) :
    ∃ A, IU11121.Positive V.toSets b μ A ∧ ∀ w, V.mem w A → V.app w V.empty = v := by
  have m := V.laws.infinity.1.1
  obtain ⟨mf,ev⟩ := singleton_map V.laws V.empty mv
  have fin := finite_singleton V.laws m
  obtain ⟨A,ma,cy,_⟩ := cylinder law.alg fin mf
  obtain ⟨S,sp⟩ := V.map_space (V.singleton V.empty) V.two
  obtain ⟨mc,_,ne⟩ := cylinder_value law.alg.1 law.led fin mf cy sp
  refine ⟨A,⟨ma,by rw [law.same mc];exact ne⟩,?_⟩
  intro w mw
  exact (((cy _).mp mw).2 _ ((singleton_iff V.laws _ _).mpr rfl)).trans ev

theorem misses_tail (std : StandardApp V) (law : Data V V.omega Y b c g μ)
    (mv : V.mem v V.two) (n : Iℕ V) :
    ∃ T, V.mem T b ∧ V.app μ T = V.empty ∧ ∀ w, V.mem w Y →
      (¬ ∃ i, V.mem i V.omega ∧ ¬ V.mem i n.val ∧ V.app w i = v) → V.mem w T := by
  obtain ⟨E,ed⟩ := V.cut Y (push V.omega (push n.val (V.env v)))
    (fun z => ¬ ∃ i, V.mem i (z 1) ∧ ¬ V.mem i (z 2) ∧ V.app (z 0) i = z 3)
    (by solveTree11121 std)
  obtain ⟨T,mt,_,inc,ess⟩ := essential_region law.probability law.probability.1.2.1 E
  refine ⟨T,mt,?_,fun _ m e => inc _ m ((ed _).mpr ⟨m,e⟩)⟩
  by_contra ne
  obtain ⟨A,pa,rd⟩ := first_bit_pos law mv
  obtain ⟨U,fu,hit⟩ := fresh_view law law ⟨mt,ne⟩ pa
  obtain ⟨a,ua⟩ := finite_omega_bound fu
  obtain ⟨h,mh,ih,ev⟩ := shift_stream std (a+n)
  obtain ⟨p,ln⟩ := lens_of law.alg.1 law.alg.1 mh ih
  have l (i : Iℕ V) : a+n ≤ i+(a+n) := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
  have away : Away V h V.omega U := by
    intro i mi mem
    let k : Iℕ V := ⟨i,mi⟩
    have t : V.mem (k+(a+n)).val a.val := (ev k) ▸ ua _ mem
    exact (ProductSpace.N.lt.mpr t).not_ge
      ((le_add_of_nonneg_right (ProductSpace.N.nonneg n)).trans (l k))
  obtain ⟨B,pre⟩ := project_event ln.mp A
  obtain ⟨S,it⟩ := intersection V.laws T B
  have pos := hit _ _ _ _ ln away pre it
  refine pos.2 (ess _ pos.1 (fun _ m => ((it _).mp m).1) ?_)
  intro w mw me
  obtain ⟨wz,ma⟩ := (pre _).mp ((it _).mp mw).2
  have eq := rd _ ma
  have mn := V.laws.infinity.1.1
  rw [ln.view _ wz _ mn] at eq
  refine ((ed _).mp me).2 ⟨_,(mh.2 _ mn).1,?_,eq⟩
  intro bad
  have t : V.mem ((0:Iℕ V)+(a+n)).val n.val := (ev 0) ▸ bad
  exact (ProductSpace.N.lt.mpr t).not_ge
    ((le_add_of_nonneg_left (ProductSpace.N.nonneg a)).trans (l 0))

end
end IU11121.Spectra.FreshRows
