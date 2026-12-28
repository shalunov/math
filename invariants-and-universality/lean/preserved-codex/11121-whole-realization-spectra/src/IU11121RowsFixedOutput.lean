import IU11121RowsGraphSystem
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

def FixOutput (V : ZFCModel.{0}) (r k a x y z : V.obj) :=
  (∀ i, V.mem i k → V.app z i = V.app (V.app r i) (V.app x i)) ∧
    ∀ i, V.mem i a → ¬V.mem i k → V.app z i = V.app y i

theorem dFixOutput (std : StandardApp V) (r k a x y z : Nat) :
    V.D (fun v => FixOutput V (v r) (v k) (v a) (v x) (v y) (v z)) := by
  unfold FixOutput
  solveTree11121 std

theorem fix_output (std : StandardApp V) (nd : Node V.toSets .star N r k)
    (box : DigitBox V N a e f X) (sp : Space V a Y) (ka : V.sub k a)
    (mx : V.mem x X) (my : V.mem y Y) :
    ∃ z, V.mem z Y ∧ FixOutput V r k a x y z := by
  obtain ⟨R,rr⟩ := V.relate a V.two (push k (push r (push x (V.env y))))
    (fun t => (V.mem (t 0) (t 2) → t 1 = V.app (V.app (t 3) (t 0)) (V.app (t 4) (t 0))) ∧
      (¬V.mem (t 0) (t 2) → t 1 = V.app (t 5) (t 0))) (by solveTree11121 std)
  obtain ⟨z,mz,ev⟩ := select rr (by
    intro i mi
    by_cases m : V.mem i k
    · exact ⟨_,((nd.2.2 _ m).2 _ (((box _).mp mx).2.1 _ mi)).1,fun _ => rfl,
        fun no => (no m).elim⟩
    exact ⟨_,(((sp _).mp my).2 _ mi).1,fun h => (m h).elim,fun _ => rfl⟩)
  exact ⟨z,(sp _).mpr mz,fun _ i => (ev _ (ka _ i)).1 i,fun _ i => (ev _ i).2⟩

theorem corrected_pairs (std : StandardApp V) (nd : Node V.toSets .star N r k)
    (box : DigitBox V N a e f X) (sp : Space V a Y) (ka : V.sub k a)
    (pr : V.Product X Y J) (G : V.obj) :
    ∃ H, V.sub H J ∧
      (∀ x y, V.mem x X → V.mem y Y → V.mem (V.ordered x y) G →
        ∃ z, V.mem (V.ordered x z) H ∧ FixOutput V r k a x y z) ∧
      ∀ x z, V.mem (V.ordered x z) H → ∃ y, V.mem (V.ordered x y) G ∧ FixOutput V r k a x y z := by
  obtain ⟨H,rd⟩ := V.cut J (push G (push r (push k (V.env a))))
    (fun t => ∃ x y z, t 0 = V.ordered x z ∧ V.atPair (t 1) x y ∧
      FixOutput V (t 2) (t 3) (t 4) x y z)
    (by repeat' first | apply dFixOutput std | apply D.some | apply D.both | apply D.orderedEq | apply D.atPair)
  refine ⟨H,fun _ m => ((rd _).mp m).1,?_,?_⟩
  · intro x y mx my gxy
    obtain ⟨z,mz,fix⟩ := fix_output std nd box sp ka mx my
    exact ⟨z,(rd _).mpr ⟨(pr _).mpr ⟨_,_,mx,mz,rfl⟩,x,y,z,rfl,gxy,fix⟩,fix⟩
  intro x z xz
  obtain ⟨u,y,v,e,uy,fix⟩ := ((rd _).mp xz).2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (show V.ordered x z = V.ordered u v from e)
  exact ⟨y,uy,fix⟩

end
end IU11121.Spectra.FreshRows
