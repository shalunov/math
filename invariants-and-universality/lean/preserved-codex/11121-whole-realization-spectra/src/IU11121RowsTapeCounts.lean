import IU11121RowsMatchingTape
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
variable {R : V.obj} {side : Bool}

def TapePart (V : ZFCModel.{0}) (p T D s A : V.obj) :=
  ∀ w, V.mem w A ↔ V.mem w D ∧ MatchesTape V p T s w

theorem tapePartD (std : StandardApp V) (p T D s A : Nat) :
    V.D (fun z => TapePart V (z p) (z T) (z D) (z s) (z A)) := by
  unfold TapePart
  repeat' first | apply matchesTapeD std | apply ZFCModel.D.every | apply ZFCModel.D.both | apply ZFCModel.D.iff | apply ZFCModel.D.atom

theorem tape_part (std : StandardApp V) (p T D s : V.obj) :
    ∃ A, TapePart V p T D s A :=
  V.cut D (push p (push T (V.env s))) (fun z => MatchesTape V (z 1) (z 2) (z 3) (z 0))
    (by apply matchesTapeD std)

def TapeCounts (V : ZFCModel.{0}) (p T D B f : V.obj) :=
  V.Map f T V.omega ∧ ∀ s, V.mem s T → (V.mem s B → amountAt V f s = 0) ∧
    (¬V.mem s B → ∀ A, TapePart V p T D s A → amountAt V f s = number V A)

theorem tape_counts (std : StandardApp V) (p T B : V.obj) (fin : FiniteSet V D) :
    ∃ f, TapeCounts V p T D B f := by
  obtain ⟨R,h⟩ := V.relate T V.omega (push p (push T (push D (push B (V.env V.empty)))))
    (fun z => (V.mem (z 0) (z 5) → z 1 = z 6) ∧ (¬ V.mem (z 0) (z 5) →
      ∃ A, TapePart V (z 2) (z 3) (z 4) (z 0) A ∧ NumberGraph V A (z 1)))
    (by repeat' first | apply tapePartD std | apply dNumberGraph | apply ZFCModel.D.equal | apply ZFCModel.D.atom |
          apply ZFCModel.D.neg | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.imp)
  change V.Rel T V.omega R (fun s x => (V.mem s B → x = V.empty) ∧ (¬ V.mem s B →
    ∃ A, TapePart V p T D s A ∧ NumberGraph V A x)) at h
  obtain ⟨f,mf,ev⟩ := select h (by
    intro s _
    by_cases mb : V.mem s B
    · exact ⟨V.empty,V.laws.infinity.1.1,fun _ => rfl,fun t => (t mb).elim⟩
    obtain ⟨A,part⟩ := tape_part std p T D s
    have fa := fin_sub fin (show V.sub A D from fun _ t => ((part _).mp t).1)
    exact ⟨_,(number V A).num,fun t => (mb t).elim,fun _ => ⟨A,part,(number_graph fa).mpr rfl⟩⟩)
  refine ⟨f,mf,?_⟩
  intro s ms
  constructor
  · intro m
    apply ProductSpace.N.ext
    rw [amountAt,num_recover (mf.2 _ ms).1]
    exact (ev _ ms).1 m
  intro no A part
  obtain ⟨X,t,k⟩ := (ev _ ms).2 no
  obtain rfl := V.laws.ext _ _ (fun w => (t w).trans (part w).symm)
  have fa := fin_sub fin (show V.sub X D from fun _ m => ((t _).mp m).1)
  apply ProductSpace.N.ext
  rw [amountAt,num_recover (mf.2 _ ms).1]
  exact (number_graph fa).mp k

theorem TapeCounts.value (fc : TapeCounts V p T D B f) (ms : V.mem s T)
    (pt : TapePart V p T D s A) (safe : ∀ w, V.mem w A → ¬ V.mem s B) :
    amountAt V f s = number V A := by
  by_cases m : V.mem s B
  · have eq : A = V.empty := empty_bound fun w mw => (safe w mw m).elim
    rw [(fc.2 _ ms).1 m,eq]
    exact (number_val (0:Iℕ V)).symm
  exact (fc.2 _ ms).2 m _ pt

end
end IU11121.Spectra.FreshRows
