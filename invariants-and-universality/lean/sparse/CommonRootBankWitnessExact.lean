module
public import CommonRootRouterExact
public import LegalBankAssemblyExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.CommonRootRouter
open MenuNormalization OpenMenu OpenReceiver PacketGraft MenuTail
open IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {κ m χ : Cardinal.{u}} (M : Bank P κ m)
variable (d₀ : DegreeCode κ) (h₀ : M.cutoff ≤ d₀.value) (C : Chart (κ:=κ) (k:=d₀.value) P m χ)

def augmented : Bank P κ m where
  cutoff := M.cutoff
  cap := M.cap
  lower := M.lower
  infinite := M.infinite
  menu d := if h : d = d₀ then insert (congrArg (fun d : DegreeCode κ => Packet P κ m d.value) h.symm ▸ C.pkt)
    (M.menu d) else M.menu d
  menuBound d := by
    by_cases h : d = d₀
    · subst d
      rw [dite_eq_left rfl]
      exact Cardinal.mk_insert_le.trans ((add_le_add (M.menuBound d₀) le_rfl).trans_eq
        (Cardinal.add_one_eq (M.infinite.trans h₀)))
    · rw [dite_eq_right h]
      exact M.menuBound d
  usable d h := by
    obtain ⟨x,hx⟩ := M.usable d h
    by_cases hd : d = d₀
    · rw [dite_eq_left hd]
      exact ⟨x,Set.mem_insert_of_mem _ hx⟩
    · rw [dite_eq_right hd]
      exact ⟨x,hx⟩
  above d h := by
    by_cases hd : d = d₀
    · exact hd.symm ▸ h₀
    · rw [dite_eq_right hd] at h
      exact M.above d h

local notation "R" => augmented M d₀ h₀ C

theorem contains_router : C.pkt ∈ (R).menu d₀ := by
  unfold augmented
  dsimp only
  rw [dite_eq_left rfl]
  exact Set.mem_insert _ _

theorem old_menu_subset (d : DegreeCode κ) : M.menu d ⊆ (R).menu d := by
  intro x hx
  unfold augmented
  dsimp only
  by_cases h : d = d₀
  · rw [dite_eq_left h]
    exact Set.mem_insert_of_mem _ hx
  · rw [dite_eq_right h]
    exact hx

def ticket {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) : b.ord.ToType :=
  Ordinal.ToType.mk ⟨0,(Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le hb))⟩

def rootAddress : (R).Address :=
  ⟨⟨d₀,⟨⟨C.pkt,contains_router M d₀ h₀ C⟩,ticket (M.infinite.trans h₀)⟩,none⟩,[],
    ⟨rfl,C.firstBridge⟩⟩

local notation "a₀" => rootAddress M d₀ h₀ C

def centerOf : (R).frame.Owned (a₀) :=
  ⟨C.center,by
    change some C.center ≠ (R).port (a₀)
    rw [Bank.port,ite_eq_left (show (a₀).past = [] from rfl)]
    intro h
    cases h⟩

def markOf (d : J (κ:=κ) (k:=d₀.value)) : (R).frame.Owned (a₀) :=
  ⟨C.mark d,by
    change some (C.mark d) ≠ (R).port (a₀)
    rw [Bank.port,ite_eq_left (show (a₀).past = [] from rfl)]
    intro h
    cases h⟩

def centerGlobal : (R).frame.Points := ⟨a₀,centerOf M d₀ h₀ C⟩
def markGlobal (d : J (κ:=κ) (k:=d₀.value)) : (R).frame.Points := ⟨a₀,markOf M d₀ h₀ C d⟩

theorem center_bound :
    valency (R).frame.gluedSystem.graph (centerGlobal M d₀ h₀ C) ≤ χ :=
  ((R).receiver_degree (a₀) (centerOf M d₀ h₀ C)).trans_le C.centerBound

theorem mark_degree (d : J (κ:=κ) (k:=d₀.value)) :
    valency (R).frame.gluedSystem.graph (markGlobal M d₀ h₀ C d) = d.val.value := by
  have h := (R).receiver_degree (a₀) (markOf M d₀ h₀ C d)
  refine h.trans ?_
  change C.pkt.wanted (C.mark d) = _
  simp [Packet.wanted,C.markExit d]

theorem center_adj_mark (d : J (κ:=κ) (k:=d₀.value)) :
    (R).frame.gluedSystem.graph.Adj (centerGlobal M d₀ h₀ C) (markGlobal M d₀ h₀ C d) := by
  obtain ⟨t,ht,_⟩ := C.markBridge d
  have hh := ((R).frame.glued_local_edges_exact (a₀) t C.center (C.mark d)).mpr ht
  have he : (R).frame.pointIn (a₀) C.center = centerGlobal M d₀ h₀ C :=
    (R).frame.point_owned (centerOf M d₀ h₀ C)
  have hd : (R).frame.pointIn (a₀) (C.mark d) = markGlobal M d₀ h₀ C d :=
    (R).frame.point_owned (markOf M d₀ h₀ C d)
  exact iSup_adj.mpr ⟨⟨a₀,t⟩,he ▸ hd ▸ hh⟩

def branch (d : J (κ:=κ) (k:=d₀.value)) (p : M.MenuChoice d.val) : (R).Address :=
  (R).grow (a₀) (markOf M d₀ h₀ C d) (C.markExit d)
    ⟨⟨p.val,old_menu_subset M d₀ h₀ C d.val p.property⟩,ticket (M.infinite.trans (h₀.trans d.property))⟩

theorem branch_parent (d : J (κ:=κ) (k:=d₀.value)) (p : M.MenuChoice d.val) :
    (R).frame.pointIn (branch M d₀ h₀ C d p) p.val.parent = markGlobal M d₀ h₀ C d := by
  let w := branch M d₀ h₀ C d p
  have hP : w.past ≠ [] := List.cons_ne_nil _ _
  have h : some p.val.parent = (R).frame.port w := ((R).port_of_nonstart w hP).symm
  have hUp : (R).frame.up w = some (markGlobal M d₀ h₀ C d) := (R).up_grow _ _ _ _
  exact Option.some.inj (((R).frame.point_external h).symm.trans hUp)

def guest (h2 : 2 ≤ m) : Guest P m κ := by
  let X := (R).frame.gluedSystem.graph
  let hi : ℵ₀ ≤ κ := M.infinite.trans M.cap.le
  let hS := (R).receiver_size hi
  let f := GraphCode.normalIso X hS
  exact ⟨⟨GraphCode.ofGraph X hS,fun x => (valency_iso f.symm x).trans_lt ((R).receiver_cap (f.symm x))⟩,
    shape_iso _ _ f ((R).assembled_shape h2)⟩

#print axioms branch_parent
#print axioms guest
end
end IU.Root.BlockIncidence.CommonRootRouter
