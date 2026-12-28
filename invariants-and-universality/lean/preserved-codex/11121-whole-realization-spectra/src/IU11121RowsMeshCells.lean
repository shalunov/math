import IU11121RowsMesh
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def CutTests (V : ZFCModel.{0}) (i b f : V.obj) :=
  ∀ q, ∃ s, V.mem s b ∧ ∀ x, V.mem x s ↔ V.mem x i ∧ V.mem q (V.app f x)

def Cell (V : ZFCModel.{0}) (s i f m n : V.obj) :=
  ∀ x, V.mem x s ↔ V.mem x i ∧ ∃ w, V.atPair f x w ∧ Grid V w m n

theorem cell_iff (mf : V.Map f i u) :
    Cell V s i f m n ↔ ∀ x, V.mem x s ↔ V.mem x i ∧ Grid V (V.app f x) m n := by
  refine forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun mx => ?_)
  exact ⟨fun ⟨_,e,h⟩ => (map_at mf e).symm ▸ h,fun h => ⟨_,(mf.2 _ mx).2,h⟩⟩

theorem measurable_cell (sig : Sigma V.toSets i b) (mf : V.Map f i u)
    (test : CutTests V i b f) (m : V.obj) (mn : V.mem n V.omega) :
    ∃ s, V.mem s b ∧ Cell V s i f m n := by
  obtain ⟨a,ma,ha⟩ := test (V.ordered n m)
  obtain ⟨d,md,hd⟩ := test (V.ordered (V.succ n) m)
  by_cases zero : n = V.empty
  · obtain ⟨s,dif⟩ := difference V.laws i d
    refine ⟨_,sig.2.2.1 _ _ _ sig.2.1 md dif,(cell_iff mf).mpr ?_⟩
    intro x
    rw [dif,hd]
    unfold Grid
    tauto
  obtain ⟨s,dif⟩ := difference V.laws a d
  refine ⟨_,sig.2.2.1 _ _ _ ma md dif,(cell_iff mf).mpr ?_⟩
  intro x
  rw [dif,ha,hd]
  unfold Grid
  tauto

def MeshEvent (V : ZFCModel.{0}) (i f g j s : V.obj) :=
  ∃ m k n l a e, j = V.ordered m k ∧ k = V.ordered n l ∧
    Cell V a i f m n ∧ Cell V e i g m l ∧ Intersection V.toSets a e s

theorem dCell (V : ZFCModel.{0}) (s i f m n : Nat) :
    V.D (fun z => Cell V (z s) (z i) (z f) (z m) (z n)) := by
  unfold Cell
  repeat' first | apply dGrid | apply D.every | apply D.iff | apply D.atom | apply D.both |
    apply D.some | apply D.atPair

theorem dMeshEvent (V : ZFCModel.{0}) (i f g j s : Nat) :
    V.D (fun z => MeshEvent V (z i) (z f) (z g) (z j) (z s)) := by
  unfold MeshEvent Intersection
  repeat' first | apply dCell | apply D.orderedEq | apply D.every | apply D.iff |
    apply D.atom | apply D.both | apply D.some

theorem mesh_unique (a : MeshEvent V i f g j s) (b : MeshEvent V i f g j t) : s = t := by
  obtain ⟨m,k,n,l,p,q,h,k',c,d,cap⟩ := a
  obtain ⟨m',k₁,n',l',p',q',h',k₂,c',d',cap'⟩ := b
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (h.symm.trans h')
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (k'.symm.trans k₂)
  exact V.laws.ext _ _ fun z => (cap z).trans ((and_congr ((c z).trans (c' z).symm)
    ((d z).trans (d' z).symm)).trans (cap' z).symm)

end
end IU11121.Spectra.FreshRows
