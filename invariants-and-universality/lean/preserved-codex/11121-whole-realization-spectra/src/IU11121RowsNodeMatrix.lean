import IU11121RowsAverageLoss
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

def MatrixColumn (V : ZFCModel.{0}) (κ : Measured.Kind)
    (N T A s k g H j b : V.obj) (c : Iℕ V) :=
  ∃ f X, V.Map f T V.omega ∧ (∀ v, V.mem v T → V.sub (V.app f v) b) ∧
    (∀ v, V.mem v A → V.app f v = V.app (V.app H v) j) ∧
    WordTickets V κ N T f s k X ∧
    weightBelow V X g = c * internalExp 2 (number V g)

theorem node_matrix (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {k a e : Iℕ V} (nd : Node V.toSets κ N s k.val)
    (cr : Creature V.toSets κ Φ N k.val n g P)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k.val v ∧ V.app v k.val = w)
    (ch : ChildrenAt V κ N T s k.val A) (fa : FiniteSet V A)
    (sp : Space V (arity V.toSets κ N k.val) F)
    (ms : V.mem s T) (mf : V.Map f T V.omega)
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) α.val)
    (old : LocalBound V.toSets κ N T f s k.val g) (fj : FiniteSet V J)
    (mh : V.Map H A Z) (rows : ∀ v, V.mem v A → V.Map (V.app H v) J V.omega)
    (cap : ∀ v, V.mem v A → ∀ j, V.mem j J → V.sub (V.app (V.app H v) j) β.val)
    (avg : ∀ v, V.mem v A → number V J * (amountAt V f v*a) ≤
      unitTotal V J (V.app H v) + number V J * e) :
    ∃ (c : V.obj → Iℕ V) (t : Iℕ V), Tally V J c t ∧
      number V J * (amountAt V f s*(number V F*a)) ≤
        t * internalExp 2 (number V g) + number V J * (number V F*e) ∧
      ∀ j, V.mem j J → c j * internalExp 2 (number V g) ≤ number V F * β ∧
        MatrixColumn V κ N T A s k.val g H j β.val (c j) := by
  have sub : V.sub A T := fun _ v => ((ch _).mp v).1
  obtain ⟨c,t,rt,ct,each⟩ := tally_columns fa fj sub mh rows
  refine ⟨c,t,ct,?_,?_⟩
  · obtain ⟨X,b,wx,fx,child,eq,_⟩ := child_totals std sc nd cr pos ch fa mf bd sp
    have ge := (local_equivalence std sc nd wx fx (finite_num V (mf.2 _ ms).1) bd sp).mp
      old _ (mask_self sc (k:=k) cr)
    rw [eq] at ge
    apply row_loss ge (child_count std sc nd cr pos ch fa sp)
    apply tally_le (tally_scale child (number V J*a)) (tally_add rt (tally_const fa (number V J*e)))
    intro v mv
    rw [← mul_assoc,mul_comm (amountAt V f v),mul_assoc]
    exact avg _ mv
  intro j mj
  obtain ⟨u,mu,ev,out⟩ := column_map sub mh rows mj
  have bu (v) (m : V.mem v T) : V.sub (V.app u v) β.val := by
    by_cases h : V.mem v A
    · rw [ev _ h];exact cap _ h _ mj
    rw [out _ m h];exact fun _ l => (V.laws.empty_spec _ l).elim
  obtain ⟨X,b,wx,_,child,eq,up⟩ := child_totals std sc nd cr pos ch fa mu bu sp
  have eb : b = c j := tally_unique child (tally_congr (each _ mj)
    (fun _ v => congrArg (number V) (ev _ v).symm))
  rw [eb] at eq
  rw [eq] at up
  exact ⟨up,u,X,mu,bu,ev,wx,eq⟩

end
end IU11121.Spectra.FreshRows
