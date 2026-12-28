import IU11121RowsTicketTotal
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

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem tally_swap (fi : FiniteSet V I) (fj : FiniteSet V J) (mf : V.Map F I X)
    (rows : ∀ i, V.mem i I → V.Map (V.app F i) J V.omega)
    (cols : ∀ j, V.mem j J → Tally V I (fun i => amountAt V (V.app F i) j) (b₀ j)) :
    ∃ t : Iℕ V, Tally V I (fun i => unitTotal V J (V.app F i)) t ∧ Tally V J b₀ t := by
  obtain ⟨P,pr⟩ := V.cartesian I J
  obtain ⟨R,rr⟩ := V.relate P V.omega (V.env F)
    (fun z => ∃ i j f, z 0 = V.ordered i j ∧ V.atPair (z 2) i f ∧ V.atPair f j (z 1))
    (by sets16410)
  obtain ⟨g,mg,ev⟩ := select rr (by
    intro z mz
    obtain ⟨i,j,mi,mj,e⟩ := (pr _).mp mz
    exact ⟨_,((rows _ mi).2 _ mj).1,i,j,_,e,(mf.2 _ mi).2,((rows _ mi).2 _ mj).2⟩)
  have read (i j) (mi : V.mem i I) (mj : V.mem j J) :
      amountAt V g (V.ordered i j) = amountAt V (V.app F i) j := by
    obtain ⟨x,y,f,e,xf,zy⟩ := ev _ ((pr _).mpr ⟨i,j,mi,mj,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (show V.ordered i j = V.ordered x y from e)
    change V.atPair F i f at xf
    rw [map_at mf xf]
    exact congrArg (number V) (map_at (show V.Map f J V.omega from map_at mf xf ▸ rows _ mi) zy).symm
  have all := (unit_tally (finite_prod fi fj pr) mg).1
  exact ⟨_,tally_collapse pr all (fun _ mi =>
    tally_congr (unit_tally fj (rows _ mi)).1 fun _ mj => (read _ _ mi mj).symm),
    tally_collapse_rev pr all (fun _ mj =>
      tally_congr (cols _ mj) fun _ mi => (read _ _ mi mj).symm)⟩

theorem column_map (sub : V.sub I T) (mf : V.Map F I X)
    (rows : ∀ i, V.mem i I → V.Map (V.app F i) J V.omega) (mj : V.mem j J) :
    ∃ f, V.Map f T V.omega ∧ (∀ i, V.mem i I → V.app f i = V.app (V.app F i) j) ∧
      ∀ i, V.mem i T → ¬V.mem i I → V.app f i = V.empty := by
  obtain ⟨R,rr⟩ := V.relate T V.omega (push I (push F (push j (V.env V.empty))))
    (fun z => (V.mem (z 0) (z 2) → ∃ u, V.atPair (z 3) (z 0) u ∧ V.atPair u (z 4) (z 1)) ∧
      (¬V.mem (z 0) (z 2) → z 1 = z 5)) (by sets16410)
  obtain ⟨f,mg,ev⟩ := select rr (by
    intro i _
    by_cases mi : V.mem i I
    · exact ⟨_,((rows _ mi).2 _ mj).1,fun _ => ⟨_,(mf.2 _ mi).2,((rows _ mi).2 _ mj).2⟩,
        fun no => (no mi).elim⟩
    exact ⟨_,V.laws.infinity.1.1,fun m => (mi m).elim,fun _ => rfl⟩)
  refine ⟨f,mg,?_,fun _ m => (ev _ m).2⟩
  intro i mi
  obtain ⟨u,fu,uy⟩ := (ev _ (sub _ mi)).1 mi
  have e : V.app F i = u := map_at mf fu
  subst u
  exact (map_at (rows _ mi) uy).symm

theorem tally_columns (fi : FiniteSet V I) (fj : FiniteSet V J) (sub : V.sub I T)
    (mf : V.Map F I X) (rows : ∀ i, V.mem i I → V.Map (V.app F i) J V.omega) :
    ∃ (b : V.obj → Iℕ V) (t : Iℕ V),
      Tally V I (fun i => unitTotal V J (V.app F i)) t ∧ Tally V J b t ∧
      ∀ j, V.mem j J → Tally V I (fun i => amountAt V (V.app F i) j) (b j) := by
  have total (j) : ∃ d : Iℕ V, V.mem j J →
      Tally V I (fun i => amountAt V (V.app F i) j) d := by
    by_cases mj : V.mem j J
    · obtain ⟨f,m,ev,_⟩ := column_map sub mf rows mj
      obtain ⟨g,mg,eq⟩ := restrict_map m sub
      exact ⟨_,fun _ => tally_congr (unit_tally fi mg).1
        (fun _ mi => congrArg (number V) ((eq _ mi).trans (ev _ mi)))⟩
    exact ⟨0,fun m => (mj m).elim⟩
  choose b hb using total
  obtain ⟨t,r,c⟩ := tally_swap fi fj mf rows hb
  exact ⟨b,t,r,c,hb⟩

end
end IU11121.Spectra.FreshRows
