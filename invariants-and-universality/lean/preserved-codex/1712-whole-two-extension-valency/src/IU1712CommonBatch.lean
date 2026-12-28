import IU1712OrdinaryPair
/-! A single name for all graphs on subsets of L together with all
L-indexed (or smaller) families of these graphs. Larger or differently
labelled batches are already handled by Operations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion
variable {M N L X D I F t : ZFSet.{u}} {P : InternalForcing M} {G : Set P.Conditions}
variable {B : GroundZF M} {k : Kind}
local notation "Name" => Relative.Code P

def diagrams (B : GroundZF M) (l : Name) : Name :=
  Relative.Code.cross B (Relative.Code.power B l)
    (Relative.Code.power B (Relative.Code.cross B l l))

def batch (B : GroundZF M) (l : Name) : Name :=
  Relative.Code.join B (diagrams B l) (Relative.Code.cross B (Relative.Code.power B l)
    (Relative.Code.power B (Relative.Code.cross B l (diagrams B l))))

theorem in_diagrams (B : GroundZF M) (l : Name) (g : Generic P G)
    (xm : X ∈ extension P G) (dm : D ∈ extension P G) (s : X ⊆ l.get G) (d : Simple X D) :
    pair X D ∈ (diagrams B l).get G := by
  rw [diagrams,Relative.Code.cross_get B _ _ g,pair_mem_prod]
  refine ⟨((Relative.Code.power_get B l g).2 _).mpr ⟨xm,s⟩,
    ((Relative.Code.power_get B _ g).2 _).mpr ⟨dm,?_⟩⟩
  rw [Relative.Code.cross_get B _ _ g]
  intro z h
  obtain ⟨a,ax,b,bx,rfl⟩ := d.1 _ h
  exact pair_mem_prod.mpr ⟨s ax,s bx⟩

theorem guest_simple (h : Guest N k L X D) : Simple X D := by
  cases k with
  | unrestricted => exact h.1
  | ordinary | valency => exact h.1.1
  | forest => exact h.1.1.1
  | bipartite => exact h.1

theorem host_simple (h : Host N k L X D) : Simple X D := by
  cases k with
  | unrestricted | bipartite => exact h.1
  | ordinary | valency => exact h.1.1
  | forest => exact h.1.1.1

def OnLabels (N L I F : ZFSet.{u}) :=
  I ⊆ L ∧ ∀ i ∈ I, ∀ X D, Relative.At N F i X D → X ⊆ L

theorem in_batch (B : GroundZF M) (l : Name) (g : Generic P G)
    (im : I ∈ extension P G) (fm : F ∈ extension P G)
    (labels : OnLabels (extension P G) (l.get G) I F) (h : Hosts (extension P G) k L I F) :
    pair I F ∈ (batch B l).get G := by
  rw [batch,Relative.Code.join_get,mem_union]
  right
  rw [Relative.Code.cross_get B _ _ g,pair_mem_prod]
  refine ⟨((Relative.Code.power_get B l g).2 _).mpr ⟨im,labels.1⟩,
    ((Relative.Code.power_get B _ g).2 _).mpr ⟨fm,?_⟩⟩
  rw [Relative.Code.cross_get B _ _ g]
  intro z p
  obtain ⟨⟨C,_,fn⟩,rows⟩ := h
  obtain ⟨i,hi,b,_,rfl⟩ := mem_prod.mp (fn.1 p)
  obtain ⟨X,xm,D,dm,e,d⟩ := rows _ hi
  have sub := labels.2 _ hi _ _ e
  obtain ⟨_,_,rfl,u⟩ := e
  obtain rfl := single fn p u
  exact pair_mem_prod.mpr ⟨labels.1 hi,in_diagrams B l g xm dm sub (host_simple d)⟩

/-- For these labels there is a single ground stock, including the same
winning family used to respond to all guests below any requested condition. -/
def UniformTables (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    (k : Kind) (L t : ZFSet.{u}) :=
  let N := extension P G
  ∃ lm : L ∈ M, ∃ tm : t ∈ M, ∃ om : ({∅} : ZFSet.{u}) ∈ M,
  ∃ C R U S V T W, Tables B lm tm om k (batch B (Relative.Code.old B P lm)) C R U S V T W ∧
  (∀ q ∈ G, ∃ w ∈ N, ReadEntry G R U ∅ w q ∧ Win N k L t w ∧
    ∀ X ∈ N, ∀ D ∈ N, X ⊆ L → Guest N k L X D →
      ∀ p ∈ G, ∃ y ∈ N, ReadEntry G S V (pair w (pair X D)) y p ∧
        Response N k (pair w (pair X D)) y) ∧
  (∀ I ∈ N, ∀ F ∈ N, OnLabels N L I F → Hosts N k L I F → ¬ Below N t I →
    ∀ p ∈ G, ∃ x ∈ N, ReadEntry G T W (pair I F) x p ∧ Miss N k L (pair I F) x)

theorem uniform_tables (lm : L ∈ M) (g : Generic P G) (op : Operations B P G k L t) :
    UniformTables B P G k L t := by
  let l := Relative.Code.old B P lm
  obtain ⟨_,tm,om,C,R,U,S,V,T,W,b,up,down⟩ := op (batch B l)
  have e : l.get G = L := Relative.Code.old_get B lm g
  refine ⟨lm,tm,om,C,R,U,S,V,T,W,b,?_,?_⟩
  · intro q qg
    obtain ⟨w,m,r,h,u⟩ := up q qg
    refine ⟨w,m,r,h,?_⟩
    intro X xm D dm s d
    apply u _ xm _ dm _ d
    rw [batch,Relative.Code.join_get,mem_union]
    exact .inl (in_diagrams B l g xm dm (e.symm ▸ s) (guest_simple d))
  intro I im F fm a h
  exact down _ im _ fm (in_batch B l g im fm (e.symm ▸ a) h) h

end IU1712.Pairing
end
