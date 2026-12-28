import IU11121RowsBitPermutation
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

def GraphFailure (V : ZFCModel.{0}) (N a h L k x y s : V.obj) :=
  (Node V.toSets .star N s h ∧ ¬V.mem x (V.app L s)) ∨
    ∃ i w, V.mem i a ∧ V.sub k i ∧ V.atPair s i w ∧ V.app w (V.app x i) ≠ V.app y i

def GraphObstructions (V : ZFCModel.{0}) (N T a h L X Y B : V.obj) :=
  ∀ k x y s, V.mem k V.omega → V.mem x X → V.mem y Y →
    (V.mem s (V.app (V.app B k) (V.ordered x y)) ↔ V.mem s T ∧ GraphFailure V N a h L k x y s)

theorem dGraphFailure (std : StandardApp V) (N a h L k x y s : Nat) :
    V.D (fun z => GraphFailure V (z N) (z a) (z h) (z L) (z k) (z x) (z y) (z s)) := by
  unfold GraphFailure
  solveTree11121 std

def FailureEntry (V : ZFCModel.{0}) (N T a h L k j b : V.obj) :=
  ∃ x y, j = V.ordered x y ∧ ∀ s, V.mem s b ↔ V.mem s T ∧ GraphFailure V N a h L k x y s

theorem dFailureEntry (std : StandardApp V) (N T a h L k j b : Nat) :
    V.D (fun z => FailureEntry V (z N) (z T) (z a) (z h) (z L) (z k) (z j) (z b)) := by
  unfold FailureEntry
  repeat' first | apply dGraphFailure std | apply D.orderedEq | apply D.every | apply D.iff | apply D.atom | apply D.both | apply D.some

theorem obstruction_rows (std : StandardApp V) (pr : V.Product X Y J) (N T a h L : V.obj) :
    ∃ B, GraphObstructions V N T a h L X Y B := by
  obtain ⟨S,maps⟩ := V.map_space J (V.power T)
  obtain ⟨R,rr⟩ := V.relate V.omega S (push N (push T (push a (push h (push L (V.env J))))))
    (fun z => ∀ j, V.mem j (z 7) → ∃ b, V.atPair (z 1) j b ∧
      FailureEntry V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) j b)
    (by repeat' first | apply dFailureEntry std | apply D.atPair | apply D.every | apply D.imp | apply D.atom | apply D.both | apply D.some)
  obtain ⟨B,mb,read⟩ := select rr (by
    intro k _
    obtain ⟨D₀,dd⟩ := V.relate J (V.power T) (push N (push T (push a (push h (push L (V.env k))))))
      (fun z => FailureEntry V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 0) (z 1))
      (by apply dFailureEntry std)
    obtain ⟨f,mf,ev⟩ := select dd (by
      intro j mj
      obtain ⟨x,y,_,_,e⟩ := (pr _).mp mj
      obtain ⟨b,rd⟩ := V.cut T (push N (push a (push h (push L (push k (push x (V.env y)))))))
        (fun z => GraphFailure V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 0))
        (dGraphFailure std 1 2 3 4 5 6 7 0)
      exact ⟨b,(V.laws.power_spec _ _).mpr (fun _ m => ((rd _).mp m).1),x,y,e,rd⟩)
    exact ⟨f,(maps _).mpr mf,fun j mj => ⟨_,(mf.2 _ mj).2,ev j mj⟩⟩)
  refine ⟨B,?_⟩
  intro k x y s mk mx my
  have mf := (maps _).mp (mb.2 _ mk).1
  obtain ⟨b,at',u,v,e,rd⟩ := read k mk _ ((pr _).mpr ⟨x,y,mx,my,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (show V.ordered x y = V.ordered u v from e)
  rw [map_at mf (show V.atPair (V.app B k) (V.ordered x y) b from at')]
  exact rd _

end
end IU11121.Spectra.FreshRows
