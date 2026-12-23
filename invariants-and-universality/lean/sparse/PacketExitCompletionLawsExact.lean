module
public import PacketExitCompletionExact
public import AllComponentMetricExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)

def localRoot : (i : Index A) → X A i
  | none => A.parent
  | some _ => BridgePacket.zero

theorem localConnected (i : Index A) : ((complete A).localSys i).incidence.Preconnected := by
  cases i with
  | none => exact A.connected
  | some _ => exact BridgePacket.base_connected

theorem localAcyclic (i : Index A) : CycleFree ((complete A).localSys i).incidence := by
  cases i with
  | none => exact A.acyclic
  | some _ => exact BridgePacket.base_acyclic

theorem localWhole (i : Index A) (t : B A i) :
    Nonseparable (((complete A).localSys i).piece t) := by
  cases i with
  | none => exact A.whole t
  | some _ => exact BridgePacket.base_whole t

theorem localClear (i : Index A) (t : B A i) :
    ((complete A).localSys i).members t = (((complete A).localSys i).piece t).support := by
  cases i with
  | none => exact A.clears t
  | some _ => exact BridgePacket.base_clear t

theorem acyclic : CycleFree (complete A).gluedSystem.incidence :=
  (complete A).glued_incidence_cycleFree (localRoot A) (localConnected A) (localAcyclic A)
    (fun i => by cases i with
      | none => exact Or.inr rfl
      | some w => exact Or.inl rfl)

theorem connected : (complete A).gluedSystem.graph.Preconnected := by
  have hc (i : Index A) : ((complete A).localSys i).graph.Preconnected :=
    fun x y => ((complete A).localSys i).graphReach_of_incidence (localWhole A i) (localClear A i)
      (localConnected A i (.inl x) (.inl y))
  have hs (i : Index A) : startOf (complete A) i = none := by
    cases i with
    | none => exact start_of_none _ rfl
    | some w =>
      have hU : (complete A).up (some w) = some ⟨none,rootOf A w.1.val⟩ := rfl
      exact (start_of_some _ hU).trans (start_of_none _ rfl)
  intro x y
  exact same_start_reachable (complete A) (localRoot A) hc ((hs x.1).trans (hs y.1).symm)

theorem exact_blocks :
    ∀ K, IsMaximalBlock (complete A).gluedSystem.graph K ↔ ∃! t, K = (complete A).gluedSystem.piece t :=
  InternalSparse.maximal_iff_system_piece _ (acyclic A)
    (fun ⟨i,t⟩ => InternalSparse.SplitCompletion.nonseparable_map _ (localWhole A i t))

theorem leaf_no_children {w : Leaf A} (z : (complete A).Owned (some w)) :
    ∀ i, (complete A).up i ≠ some ⟨some w,z⟩ := by
  intro i he
  cases i with
  | none => cases he
  | some i =>
    have h := congrArg Sigma.fst (Option.some.inj he)
    cases h

theorem strict_cap (hB : ℵ₀ ≤ b) (hb : b < κ) (x : (complete A).Points) :
    valency (complete A).gluedSystem.graph x < κ := by
  obtain ⟨i,x⟩ := x
  cases i with
  | none =>
    let z : A.points := x.val
    have he : (embed A).point z = ⟨none,x⟩ := (complete A).point_owned x
    exact ((congrArg (valency (complete A).gluedSystem.graph) he).symm.trans
      (degree_at_old A hB z)).trans_lt (A.wanted_lt hb)
  | some w =>
    rw [closed_degree_exact (complete A) ⟨some w,x⟩ (leaf_no_children A x)]
    have hD : valency BridgePacket.base.graph x.val ≤ 2 :=
      (Cardinal.mk_subtype_le _).trans_eq BridgePacket.base_size
    exact hD.trans_lt ((by simp : (2 : Cardinal.{u}) < ℵ₀).trans_le (hB.trans hb.le))

theorem size (hB : ℵ₀ ≤ b) (hb : b < κ) : Cardinal.mk (complete A).Points ≤ κ := by
  have hk := hB.trans hb.le
  have hE : Cardinal.mk (Exit A) ≤ κ := (Cardinal.mk_subtype_le _).trans (A.point_bound.trans hb.le)
  have hL : Cardinal.mk (Leaf A) ≤ κ := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ (fun _ => κ) (fun x => (Cardinal.mk_ord_toType _).trans_le
      (exitCode A x).value_lt.le)).trans (by
      rw [Cardinal.sum_const']
      exact (mul_le_mul' hE le_rfl).trans_eq (Cardinal.mul_eq_self hk))
  have hI : Cardinal.mk (Index A) ≤ κ := by
    rw [Cardinal.mk_option]
    exact (add_le_add hL le_rfl).trans_eq (Cardinal.add_one_eq hk)
  apply glued_size_arbitrary (complete A) hk hI
  intro i
  cases i with
  | none => exact A.point_bound.trans hb.le
  | some _ => exact BridgePacket.base_size.trans_le ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hk)

theorem support_bound (h₂ : 2 ≤ m) (h : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) :
    ∀ K, IsMaximalBlock (complete A).gluedSystem.graph K → Cardinal.mk K.support ≤ m := by
  intro K hK
  obtain ⟨⟨i,t⟩,rfl,_⟩ := (exact_blocks A K).mp hK
  have he := Cardinal.mk_congr (OpenReceiver.Bank.supportRename ((complete A).localSys i |>.piece t)
    ((complete A).pointIn i)).toEquiv
  refine he.symm.trans_le ?_
  rw [← localClear A i t]
  cases i with
  | none => exact h t
  | some _ => exact (Cardinal.mk_subtype_le _).trans (BridgePacket.base_size.trans_le h₂)

#print axioms exact_blocks
#print axioms connected
#print axioms support_bound
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
