import IU11121RowsClosedMass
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

theorem dMoreInside (std : StandardApp V) (μ A S : Nat) :
    V.D (fun z => MoreInside V (z μ) (z A) (z S)) := by
  unfold MoreInside Intersection Diff
  solveTree11121 std

theorem more_split (P : Data V J Z b c g μ) (ma : V.mem A b)
    (mx : V.mem X b) (my : V.mem Y b)
    (dis : Disjoint V.toSets X Y) (u : UnionOf V.toSets X Y D)
    (hd : MoreInside V μ A D) : MoreInside V μ A X ∨ MoreInside V μ A Y := by
  obtain ⟨s,t,ds,dt,no⟩ := hd
  by_contra fail
  obtain ⟨i,xi⟩ := intersection V.laws X A
  obtain ⟨j,yj⟩ := intersection V.laws Y A
  obtain ⟨k,xk⟩ := difference V.laws X A
  obtain ⟨l,yl⟩ := difference V.laws Y A
  have mi := P.cap mx ma xi
  have mj := P.cap my ma yj
  have mk := P.diff mx ma xk
  have ml := P.diff my ma yl
  have ms := P.cap (P.cup mx my u) ma ds
  have mt := P.diff (P.cup mx my u) ma dt
  have us : UnionOf V.toSets i j s := by intro z; rw [ds,u,xi,yj];tauto
  have ut : UnionOf V.toSets k l t := by intro z; rw [dt,u,xk,yl];tauto
  have add₁ := P.additive mi mj (fun z h m => dis z ((xi z).mp h).1 ((yj z).mp m).1) us
  have add₂ := P.additive mk ml (fun z h m => dis z ((xk z).mp h).1 ((yl z).mp m).1) ut
  apply no
  apply add_mono (P.cut mi) (P.cut mj) (P.cut ms) (P.cut mk) (P.cut ml) (P.cut mt) add₁ add₂
  · exact Classical.byContradiction fun n => fail (.inl ⟨i,k,xi,xk,n⟩)
  exact Classical.byContradiction fun n => fail (.inr ⟨j,l,yj,yl,n⟩)

theorem more_point (P : Data V J Z b c g μ) (h : MoreInside V μ A D) : ∃ x, V.mem x D := by
  obtain ⟨s,t,ds,_,no⟩ := h
  by_contra empty
  have eq : s = V.empty := empty_bound (V:=V) (fun _ m => (empty ⟨_,((ds _).mp m).1⟩).elim)
  apply no
  rw [eq,P.empty]
  exact fun _ m => (V.laws.empty_spec _ m).elim

def MoreRows (V : ZFCModel.{0}) (μ A Z b K n : V.obj) :=
  ∃ D Y, V.mem D b ∧ MoreInside V μ A D ∧ Controls V Z D K ∧ Table V K D Y ∧ V.Equinum Y n

theorem dMoreRows (std : StandardApp V) (μ A Z b K n : Nat) :
    V.D (fun z => MoreRows V (z μ) (z A) (z Z) (z b) (z K) (z n)) := by
  unfold MoreRows Table
  repeat' first | apply dMoreInside std | apply dControls | apply D.equi | apply liftgraph |
    apply D.sub | apply D.some | apply D.every | apply D.both | apply D.iff |
    apply D.atom | apply tIndex | apply tTwo

end
end IU11121.Spectra.FreshRows
