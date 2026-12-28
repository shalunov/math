import IU11121RowsStarRefinement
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

theorem child_unique (sc : Scale V.toSets Φ N) (nd : Node V.toSets κ N s k)
    (cv : Child V.toSets κ N T s k v) (cu : Child V.toSets κ N U s k u)
    (e : V.app v k = V.app u k) : v = u := by
  have mv := node_map sc cv.2.1
  have mu := node_map sc cu.2.1
  apply V.map_ext mv mu
  intro i mi
  rcases (V.mem_succ _ _).mp mi with mk|rfl
  · have p := ((node_map sc nd).2 i mk).2
    exact (map_at mv (cv.2.2 _ p)).trans (map_at mu (cu.2.2 _ p)).symm
  exact e

def WordTickets (V : ZFCModel.{0}) (κ : Measured.Kind) (N T f s k X : V.obj) :=
  ∀ z, V.mem z X ↔ ∃ v i, Child V.toSets κ N T s k v ∧ V.mem i (V.app f v) ∧
    z = V.ordered (V.app v k) i

def ChildTickets (V : ZFCModel.{0}) (κ : Measured.Kind) (N T f s k h S : V.obj) :=
  ∀ z, V.mem z S ↔ ∃ v i, Child V.toSets κ N T s k v ∧ V.sub h (V.app v k) ∧
    V.mem i (V.app f v) ∧ z = V.ordered v i

theorem word_tickets (std : StandardApp V) (κ : Measured.Kind)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w)
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) b) :
    ∃ X, WordTickets V κ N T f s k X ∧ TicketSet V P b X := by
  obtain ⟨Y,pr⟩ := V.cartesian P b
  obtain ⟨X,rd⟩ := V.cut Y (push N (push T (push f (push s (V.env k)))))
    (fun z => ∃ v i, Child V.toSets κ (z 1) (z 2) (z 4) (z 5) v ∧ V.mem i (V.app (z 3) v) ∧
      z 0 = V.ordered (V.app v (z 5)) i) (by solveTree11121 std)
  refine ⟨X,?_,fun _ mz => (pr _).mp ((rd _).mp mz).1⟩
  intro z
  refine ⟨fun l => ((rd _).mp l).2,?_⟩
  rintro ⟨v,i,ch,mi,rfl⟩
  exact (rd _).mpr ⟨(pr _).mpr ⟨_,_,(pos _).mpr ⟨_,ch,rfl⟩,bd _ ch.1 _ mi,rfl⟩,v,i,ch,mi,rfl⟩

theorem child_tickets (std : StandardApp V) (κ : Measured.Kind)
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) b) (N s k h : V.obj) :
    ∃ S, ChildTickets V κ N T f s k h S := by
  obtain ⟨Y,pr⟩ := V.cartesian T b
  obtain ⟨S,rd⟩ := V.cut Y (push N (push T (push f (push s (push k (V.env h))))))
    (fun z => ∃ v i, Child V.toSets κ (z 1) (z 2) (z 4) (z 5) v ∧
      V.sub (z 6) (V.app v (z 5)) ∧ V.mem i (V.app (z 3) v) ∧ z 0 = V.ordered v i)
    (by solveTree11121 std)
  refine ⟨S,fun _ => ⟨fun l => ((rd _).mp l).2,?_⟩⟩
  rintro ⟨v,i,ch,hv,mi,rfl⟩
  exact (rd _).mpr ⟨(pr _).mpr ⟨_,_,ch.1,bd _ ch.1 _ mi,rfl⟩,v,i,ch,hv,mi,rfl⟩

end
end IU11121.Spectra.FreshRows
