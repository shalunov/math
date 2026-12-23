module
public import ActualSourceDemandExact
public import GraftRelabelExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.VariableSourcePacket
open PacketCut PacketJoin MenuCut Unfold OpenMenu ConeCoding VariablePacketCut ActualVariableCut MenuNormalization
open IU.ValencyUpper OpenReceiver PacketGraft CountablePackets
noncomputable section
variable {V B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
variable (b₀ : Cardinal.{u}) (hFree : CycleFree S.incidence)
variable (R : RootBridge S root hConn)
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
variable (hm : m < b₀) (hb : ℵ₀ ≤ b₀) (hκ : b₀ < κ)

local notation "K" => Key S root hConn b₀
local notation "st" => cutCell S root hConn b₀
local notation "F" => VariableSourceFrame.frame S root hConn b₀
local notation "C" => choice S root hConn b₀ hFree R L hm hb
local notation "T" => demand S root hConn b₀ hFree R L hm hb hκ
local notation "sz" => level S root hConn b₀
local notation "hm₁" => mBelow S root hConn b₀ hm
local notation "hb₁" => infinite S root hConn b₀ hb
local notation "sp" => packet S root hConn b₀ hFree R L hm hb
local notation "sn" => scalePacket S root hConn b₀ hFree R L hm hb hκ
local notation "ep" => pointCode S root hConn b₀ hFree R L hm hb
local notation "et" => tagCode S root hConn b₀ hFree R L hm hb
local notation "pf" => finalPoint S root hConn b₀ hFree R L hm hb hκ

def transportTag {a c : Cardinal.{u}} {A : Packet P κ m a} (h : a = c) :
    (A.tags : Type u) ≃ ((h ▸ A).tags : Type u) := by
  subst c
  exact Equiv.refl _

theorem transport_parent {a c : Cardinal.{u}} {A : Packet P κ m a} (h : a = c) :
    transportPoint h A.parent = (h ▸ A : Packet P κ m c).parent := by subst c; rfl

theorem transport_member {a c : Cardinal.{u}} {A : Packet P κ m a} (h : a = c)
    (t : A.tags) (x : A.points) :
    transportPoint h x ∈ (h ▸ A : Packet P κ m c).sys.members (transportTag h t) ↔
      x ∈ A.sys.members t := by subst c; rfl

theorem transport_edge {a c : Cardinal.{u}} {A : Packet P κ m a} (h : a = c)
    (t : A.tags) (x y : A.points) :
    ((h ▸ A : Packet P κ m c).sys.piece (transportTag h t)).Adj
      (transportPoint h x) (transportPoint h y) ↔ (A.sys.piece t).Adj x y := by subst c; rfl

theorem transport_wanted {a c : Cardinal.{u}} {A : Packet P κ m a} (h : a = c) (x : A.points) :
    (h ▸ A : Packet P κ m c).wanted (transportPoint h x) = A.wanted x := by subst c; rfl

def finalTag (i : K) :
    VariableSourceFrame.Tags S root hConn b₀ i ≃ ((sn i).tags : Type u) :=
  (et i).trans (transportTag (DegreeCode.value_encode κ (sz i) _).symm)

include hFree R L hm hb hκ in
theorem final_parent (i : K) (x : VariableSourceFrame.Points S root hConn b₀ i)
    (hx : VariableSourceFrame.External S root hConn b₀ i x.val) :
    pf i x = (sn i).parent := by
  change transportPoint (DegreeCode.value_encode κ (sz i) _).symm (ep i x) = _
  rw [port_code S root hConn b₀ hFree R L hm hb i x hx]
  exact transport_parent (DegreeCode.value_encode κ (sz i) _).symm

include hFree R L hm hb in
theorem local_member (i : K) (t : VariableSourceFrame.Tags S root hConn b₀ i)
    (x : VariableSourceFrame.Points S root hConn b₀ i) :
    ep i x ∈ (sp i).sys.members (et i t) ↔ x ∈ ((F).localSys i).members t := by
  let U := openSystem S root hConn (sz i) (C i).tag (C i).parent
  exact Relabel.member_iff U
    (pointRename S root hConn (sz i) (C i).tag (C i).parent hFree L (hm₁ i) (hb₁ i) (C i).startBound)
    (tagRename S root hConn (sz i) (C i).tag (C i).parent hFree L (hm₁ i) (hb₁ i) (C i).startBound)
    (inclTag S root hConn b₀ hFree R L hm hb i t) (inclPoint S root hConn b₀ hFree R L hm hb i x)

include hFree R L hm hb in
theorem local_edge (i : K) (t : VariableSourceFrame.Tags S root hConn b₀ i)
    (x y : VariableSourceFrame.Points S root hConn b₀ i) :
    ((sp i).sys.piece (et i t)).Adj (ep i x) (ep i y) ↔ (((F).localSys i).piece t).Adj x y := by
  let U := openSystem S root hConn (sz i) (C i).tag (C i).parent
  exact (Relabel.pieceIso U
    (pointRename S root hConn (sz i) (C i).tag (C i).parent hFree L (hm₁ i) (hb₁ i) (C i).startBound)
    (tagRename S root hConn (sz i) (C i).tag (C i).parent hFree L (hm₁ i) (hb₁ i) (C i).startBound)
    (inclTag S root hConn b₀ hFree R L hm hb i t)).map_rel_iff

theorem up_none (i : K) (h : (F).up i = none) : (T).up i = none := by
  change up S root hConn b₀ hFree R L hm hb hκ i = none
  unfold up
  rw [show VariableSourceFrame.up S root hConn b₀ i = none from h]
  rfl

theorem up_some (i j : K) (x : (F).Owned j) (h : (F).up i = some ⟨j,x⟩) :
    (T).up i = some ⟨j,pf j x.val⟩ := by
  change up S root hConn b₀ hFree R L hm hb hκ i = _
  unfold up
  rw [show VariableSourceFrame.up S root hConn b₀ i = some ⟨j,x⟩ from h]
  rfl

def rename : Rename F (T).graft where
  point := pf
  tag := finalTag S root hConn b₀ hFree R L hm hb hκ
  member := fun i t x => (local_member S root hConn b₀ hFree R L hm hb i t x).symm.trans
    (transport_member (DegreeCode.value_encode κ (sz i) _).symm (et i t) (ep i x)).symm
  edge := fun i t x y => (local_edge S root hConn b₀ hFree R L hm hb i t x y).symm.trans
    (transport_edge (DegreeCode.value_encode κ (sz i) _).symm (et i t) (ep i x) (ep i y)).symm
  ports := by
    intro i
    cases hV : (F).up i with
    | none =>
      have hP : ((F).port i).isSome = false := ((F).port_iff i).trans (by rw [hV]; rfl)
      have hZ : (F).port i = none := by
        cases h : (F).port i with
        | none => rfl
        | some y => rw [h] at hP; cases hP
      change Option.map (pf i) ((F).port i) = (T).port i
      rw [hZ]
      simp only [Demand.port,up_none S root hConn b₀ hFree R L hm hb hκ i hV,Option.map_none,Option.elim_none]
      rfl
    | some s =>
      rcases s with ⟨j,w⟩
      have hE := VariableSourceFrame.up_external S root hConn b₀ hV
      let u : VariableSourceFrame.Points S root hConn b₀ i := ⟨w.val.val,Or.inr hE⟩
      have hZ : (F).port i = some u := (VariableSourceFrame.slot_iff S root hConn b₀ i u).mpr hE
      change Option.map (pf i) ((F).port i) = (T).port i
      rw [hZ]
      change some (pf i u) = (T).port i
      rw [final_parent S root hConn b₀ hFree R L hm hb hκ i u hE]
      simp only [Demand.port,up_some S root hConn b₀ hFree R L hm hb hκ i j w hV,Option.elim_some]
      rfl

theorem glues (i : K) :
    ((F).up i).map (rename S root hConn b₀ hFree R L hm hb hκ).points = (T).graft.up i := by
  cases hu : (F).up i with
  | none =>
    exact ((T).up_graph_of_none (up_none S root hConn b₀ hFree R L hm hb hκ i hu)).symm
  | some x =>
    rcases x with ⟨j,x⟩
    have hU := up_some S root hConn b₀ hFree R L hm hb hκ i j x hu
    exact ((T).up_graph_of_some hU).symm

def exactSource : S.graph ≃g (T).graft.gluedSystem.graph :=
  (VariableSourceFrame.exact_graph S root hConn b₀ hFree).trans
    ((rename S root hConn b₀ hFree R L hm hb hκ).graphIso (glues S root hConn b₀ hFree R L hm hb hκ))

#print axioms exactSource
end
end IU.Root.BlockIncidence.VariableSourcePacket
