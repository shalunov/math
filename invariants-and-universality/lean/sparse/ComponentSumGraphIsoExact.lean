module
public import ComponentDemandSumExact
public import StrippedReceiverExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Demand
open MenuNormalization PacketGraft PacketPool
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}} {I : Type u} (D : I → Demand P κ m)
local notation "E" => sum D

theorem sum_port {i : I} (j : (D i).Index) : (E).port ⟨i,j⟩ = (D i).port j := by
  change (Option.map (sumPoint D) ((D i).up j)).elim none (fun _ => some ((D i).pkt j).parent) = _
  unfold Demand.port
  cases (D i).up j <;> rfl

def liftOwn {i : I} {j : (D i).Index} (x : (D i).graft.Owned j) :
    (E).graft.Owned ⟨i,j⟩ :=
  ⟨x.val,fun h => x.property (h.trans (sum_port D j))⟩

def liftGlobal (i : I) (x : (D i).graft.Points) : (E).graft.Points :=
  ⟨⟨i,x.1⟩,liftOwn D x.2⟩

theorem liftGlobal_injective (i : I) : Function.Injective (liftGlobal D i) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  have he : j = k := eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2
  subst k
  have heq : liftOwn D x = liftOwn D y := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk j) (Subtype.ext (congrArg (fun z : (E).graft.Owned ⟨i,j⟩ => z.val) heq))

def projectGlobal (x : (E).graft.Points) : Σ i, (D i).graft.Points :=
  ⟨x.1.1,⟨x.1.2,⟨x.2.val,fun h => x.2.property (h.trans (sum_port D x.1.2).symm)⟩⟩⟩

theorem sum_up_some {i : I} {j k : (D i).Index} {x : (D i).X k}
    (h : (D i).up j = some ⟨k,x⟩) : (E).up ⟨i,j⟩ = some ⟨⟨i,k⟩,x⟩ := by
  change Option.map (sumPoint D) ((D i).up j) = _
  rw [h]
  rfl

theorem sum_graft_up {i : I} (j : (D i).Index) :
    (E).graft.up ⟨i,j⟩ = ((D i).graft.up j).map (liftGlobal D i) := by
  cases h : (D i).up j with
  | none =>
    change (E).graftUp ⟨i,j⟩ = ((D i).graftUp j).map (liftGlobal D i)
    rw [(E).up_graph_of_none ((sum_none D j).mpr h),(D i).up_graph_of_none h]
    rfl
  | some a =>
    rcases a with ⟨k,x⟩
    change (E).graftUp ⟨i,j⟩ = ((D i).graftUp j).map (liftGlobal D i)
    rw [(E).up_graph_of_some (sum_up_some D h),(D i).up_graph_of_some h]
    rfl

set_option maxHeartbeats 450000 in
theorem sum_pointIn {i : I} (j : (D i).Index) (x : (D i).X j) :
    (E).graft.pointIn ⟨i,j⟩ x = liftGlobal D i ((D i).graft.pointIn j x) := by
  by_cases h : some x = (D i).graft.port j
  · have hE : some x = (E).graft.port ⟨i,j⟩ := h.trans (sum_port D j).symm
    let x₁ := (D i).graft.pointIn j x
    let x₂ := (E).graft.pointIn ⟨i,j⟩ x
    have h₁ : (D i).graft.up j = some x₁ := (D i).graft.point_external h
    have h₂ : (E).graft.up ⟨i,j⟩ = some x₂ := (E).graft.point_external hE
    have h₃ := sum_graft_up D j
    rw [h₁,h₂] at h₃
    exact Option.some.inj h₃
  · let w : (D i).graft.Owned j := ⟨x,h⟩
    let w' : (E).graft.Owned ⟨i,j⟩ := liftOwn D w
    exact ((E).graft.point_owned w').trans
      ((congrArg (liftGlobal D i) ((D i).graft.point_owned w)).symm)

def sumPointsEquiv : (Σ i, (D i).graft.Points) ≃ (E).graft.Points where
  toFun x := liftGlobal D x.1 x.2
  invFun := projectGlobal D
  left_inv := fun ⟨_,⟨_,_⟩⟩ => rfl
  right_inv := fun ⟨⟨_,_⟩,_⟩ => rfl

theorem sum_inc_iff {i : I} (z w : (D i).graft.Points) :
    (E).graft.gluedSystem.graph.Adj (liftGlobal D i z) (liftGlobal D i w) ↔
      (D i).graft.gluedSystem.graph.Adj z w := by
  constructor
  · intro h
    obtain ⟨⟨⟨k,j⟩,t⟩,ht⟩ := iSup_adj.mp h
    obtain ⟨u,v,h,hu,hv⟩ := (map_adj ((E).graft.pointIn ⟨k,j⟩) _ _ _).mp ht
    rw [sum_pointIn D j u] at hu
    rw [sum_pointIn D j v] at hv
    have hi : k = i := congrArg (fun t : (E).graft.Points => t.1.1) hu
    subst k
    exact iSup_adj.mpr ⟨⟨j,t⟩,(map_adj ((D i).graft.pointIn j) _ _ _).mpr
      ⟨u,v,h,liftGlobal_injective D i hu,liftGlobal_injective D i hv⟩⟩
  · intro h
    obtain ⟨⟨j,t⟩,ht⟩ := iSup_adj.mp h
    obtain ⟨u,v,h,hu,hv⟩ := (map_adj ((D i).graft.pointIn j) _ _ _).mp ht
    exact iSup_adj.mpr ⟨⟨⟨i,j⟩,t⟩,(map_adj ((E).graft.pointIn ⟨i,j⟩) _ _ _).mpr
      ⟨u,v,h,(sum_pointIn D j u).trans (congrArg (liftGlobal D i) hu),
        (sum_pointIn D j v).trans (congrArg (liftGlobal D i) hv)⟩⟩

theorem sum_separated {i j : I} {z : (D i).graft.Points} {w : (D j).graft.Points}
    (h : (E).graft.gluedSystem.graph.Adj (liftGlobal D i z) (liftGlobal D j w)) : i = j := by
  obtain ⟨⟨⟨k,l⟩,t⟩,ht⟩ := iSup_adj.mp h
  obtain ⟨u,v,_,hu,hv⟩ := (map_adj ((E).graft.pointIn ⟨k,l⟩) _ _ _).mp ht
  rw [sum_pointIn D l u] at hu
  rw [sum_pointIn D l v] at hv
  exact (congrArg (fun x : (E).graft.Points => x.1.1) hu).symm.trans
    (congrArg (fun x : (E).graft.Points => x.1.1) hv)

def sumGraphIso :
    sigmaGraph (fun i => (D i).graft.gluedSystem.graph) ≃g (E).graft.gluedSystem.graph where
  toEquiv := sumPointsEquiv D
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    constructor
    · intro h
      have hi : i = j := sum_separated D h
      subst j
      exact ⟨rfl,(sum_inc_iff D x y).mp h⟩
    · rintro ⟨h,he⟩
      change i = j at h
      subst j
      exact (sum_inc_iff D x y).mpr he

theorem sum_removed (i : I) (x : (D i).graft.Points) :
    (E).removed (liftGlobal D i x) ↔ (D i).removed x :=
  and_congr (sum_none D x.1) Iff.rfl

#print axioms sumGraphIso
#print axioms sum_removed
end
end IU.Root.BlockIncidence.OpenReceiver.Demand
