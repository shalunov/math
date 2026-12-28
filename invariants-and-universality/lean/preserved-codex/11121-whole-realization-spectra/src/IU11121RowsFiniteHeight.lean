import IU11121RowsNodeTickets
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

theorem finite_tower (fh : FiniteSet V H) (r : Nat) : FiniteSet V (tower V H r) := by
  induction r with
  | zero => exact fh
  | succ r ih =>
    let a := tower V H r
    obtain ⟨X,sp⟩ := V.map_space a V.two
    obtain ⟨R,rp⟩ := V.relate (V.power a) X (push V.one (V.env a))
      (fun z => ∀ i, V.mem i (z 0) ↔ V.mem i (z 3) ∧ V.atPair (z 1) i (z 2))
      (by sets16410)
    refine finite_of_bound (disjoint_codes rp ?_ ?_) (finite_space ih sp)
    · intro x mx
      obtain ⟨q,qp⟩ := V.relate a V.two (push x (V.env V.one))
        (fun z => V.mem (z 0) (z 2) ↔ z 1 = z 3) (by sets16410)
      obtain ⟨f,mf,h⟩ := select qp (by
        intro i _
        by_cases m : V.mem i x
        · exact ⟨V.one,(two_iff V.laws _).mpr (.inr rfl),iff_of_true m rfl⟩
        exact ⟨V.empty,(two_iff V.laws _).mpr (.inl rfl),iff_of_false m (one_ne V.laws).symm⟩)
      refine ⟨f,(sp _).mpr mf,fun i => ⟨?_,fun m => (h _ m.1).mpr (map_at mf m.2)⟩⟩
      intro m
      have mi := (V.laws.power_spec _ _).mp mx i m
      have e : V.app f i = V.one := (h _ mi).mp m
      exact ⟨mi,e ▸ (mf.2 _ mi).2⟩
    exact fun _ _ _ _ _ _ h k => V.laws.ext _ _ fun i => (h i).trans (k i).symm

theorem numeric_image_bound (fi : FiniteSet V i) (mf : V.Map f i V.omega) :
    ∃ j : Iℕ V, ∀ v, V.mem v i → V.mem (V.app f v) j.val := by
  obtain ⟨a,rd⟩ := V.cut V.omega (V.env f)
    (fun z => ∃ v, V.atPair (z 1) v (z 0)) (by sets16410)
  obtain ⟨r,hr⟩ := V.relate a i (V.env f) (fun z => V.atPair (z 2) (z 1) (z 0)) (by sets16410)
  have fa : FiniteSet V a := by
    refine finite_of_bound (disjoint_codes hr ?_ ?_) fi
    · intro y my
      obtain ⟨v,mv⟩ := ((rd _).mp my).2
      exact ⟨v,(pair_domain mf mv).1,mv⟩
    exact fun _ _ _ _ _ _ p q => (map_at mf p).symm.trans (map_at mf q)
  obtain ⟨j,mj,bj⟩ := finite_bound (V:=V) (s:=a) ⟨fun _ m => ((rd _).mp m).1,fa⟩
  exact ⟨⟨j,mj⟩,fun v mv => bj _ ((rd _).mpr ⟨(mf.2 _ mv).1,v,(mf.2 _ mv).2⟩)⟩

end
end IU11121.Spectra.FreshRows
