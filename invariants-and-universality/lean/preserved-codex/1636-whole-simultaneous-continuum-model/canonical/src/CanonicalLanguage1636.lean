import PassageModel1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Canonical
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}

def Multiple (M : Sets.{0}) (Y N p x n y : M.obj) :=
  ∃ f, M.Map f M.omega Y ∧ M.app f M.empty = p ∧
    (∀ i, M.mem i M.omega → M.app f (M.succ i) = M.productAt N (M.app f i) x) ∧ M.app f n = y

def Div (M : Sets.{0}) (Y N p : M.obj) :=
  ∀ n, M.mem n M.omega → n ≠ M.empty → ∀ x, M.mem x Y →
    ∃ y, M.mem y Y ∧ Multiple M Y N p y n x

def Rationals (M : Sets.{0}) (Y N p J : M.obj) :=
  AbelianOn M Y N p J ∧ M.AtMost Y M.omega ∧ Div M Y N p ∧
  (∀ x, M.mem x Y → ∀ n, M.mem n M.omega → n ≠ M.empty → Kills M Y N p n x → x = p) ∧
  ∃ u, M.mem u Y ∧ u ≠ p ∧ ∀ x, M.mem x Y →
    ∃ n i j a b c, M.mem n M.omega ∧ n ≠ M.empty ∧ M.mem i M.omega ∧ M.mem j M.omega ∧
      Multiple M Y N p x n a ∧ Multiple M Y N p u i b ∧ Multiple M Y N p u j c ∧
      M.productAt N a (M.productAt N b (M.app J c)) = p

def Fractions (M : Sets.{0}) (Y N p J : M.obj) :=
  AbelianOn M Y N p J ∧ M.AtMost Y M.omega ∧ Div M Y N p ∧
  (∀ x, M.mem x Y → ∃ n, M.mem n M.omega ∧ n ≠ M.empty ∧ Kills M Y N p n x) ∧
  ∀ n, M.mem n M.omega → n ≠ M.empty → ∃ u, M.mem u Y ∧ Kills M Y N p n u ∧
    (∀ i, M.mem i n → Kills M Y N p i u → i = M.empty) ∧
    ∀ x, M.mem x Y → Kills M Y N p n x → ∃ i, M.mem i M.omega ∧ Multiple M Y N p u i x

theorem abelian (a : Abelian G) : AbelianOn V.toSets G.carrier G.mul G.id G.inv :=
  ⟨Conjugation.native G,fun x y u v => congrArg Point.v (a ⟨x,u⟩ ⟨y,v⟩)⟩

theorem multiple (x : Point G) (i : V.N) :
    Multiple V.toSets G.carrier G.mul G.id x.v i.val (power x i).v := by
  have m := ((Exponents.schedule G).choose_spec x).1
  refine ⟨_,m,?_,?_,(ev_map m i.nat).symm⟩
  · rw [←ev_map m V.laws.infinity.1.1]
    exact congrArg Point.v (Exponents.start x)
  intro k h
  let j : V.N := ⟨k,h⟩
  erw [←ev_map m j.next.nat,←ev_map m h]
  exact congrArg Point.v (Exponents.step x j)

theorem positive (a : V.mem i V.omega) (b : i ≠ V.empty) : 0 < (⟨i,a⟩ : V.N) :=
  lt_of_le_of_ne (N.nonneg _) (fun e => b (congrArg N.val e.symm))

theorem nonzero (h : 0 < n) : n.val ≠ V.empty := fun e => h.ne' (N.ext e)

theorem div (h : Divisible G) : Div V.toSets G.carrier G.mul G.id := by
  intro i a b x u
  obtain ⟨y,h⟩ := h _ (positive a b) ⟨x,u⟩
  exact ⟨_,y.mem,by simpa only [h] using multiple y (⟨i,a⟩ : V.N)⟩

end Canonical
end Interval
end IU1636.Relative
