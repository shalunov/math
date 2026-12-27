import ReadNode

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {R T Y : V}

def Codes (Y : V) := ∀ j n y, M.App Y j (M.op n y) ↔ h.Node j n y

theorem node_table : ∃ Y, h.Codes Y := by
  obtain ⟨Y,_,ey⟩ := h.graph M.N (h.prod M.N h.reals)
    (fun j w => ∃ n y, w = M.op n y ∧ h.Node j n y)
    (by unfold Node Pref Hist Enc; zf_form)
  refine ⟨Y,?_⟩
  intro j n y
  constructor
  · intro e
    obtain ⟨_,_,m,x,eq,d⟩ := (ey _ _).mp e
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    exact d
  · intro d
    obtain ⟨_,_,p,c,_,e,_⟩ := id d
    exact (ey _ _).mpr ⟨((h.pairTable_spec _ _ _).mp e).2.2.1,
      h.prod_iff.mpr ⟨_,_,d.1,d.2.1,rfl⟩,n,y,rfl,d⟩

def Panels (D T k H : V) := M.IsFun H M.N (M.pow h.tape) ∧
  ∀ j A B l, M.App D j A → M.App H j B → M.AddTrace k j l → h.Screen T A (M.succ l) B

theorem choose_panels (et : h.CapGraph T) (hk : M.E k M.N)
    (fd : M.IsFun D M.N (M.pow h.tape)) : ∃ H, h.Panels D T k H := by
  let p := fun j B => ∃ A l, M.App D j A ∧ M.AddTrace k j l ∧ h.Screen T A (M.succ l) B
  obtain ⟨W,_,ew⟩ := h.graph M.N (M.pow h.tape) p
    (by unfold p Screen Window ClosedIn Thin Same Sub AddTrace; zf_form)
  let q := fun j i => ∃ B, M.App W j B ∧ h.Panel i B
  have tot (j) (hj : M.E j M.N) : ∃ i, M.E i M.N ∧ q j i := by
    obtain ⟨A,ha,ja,_⟩ := fd.2 _ hj
    obtain ⟨l,hl,sum,_⟩ := h.add_total hk hj
    obtain ⟨B,e⟩ := h.screen_exists et (h.pow.mp ha) (h.ind.2 _ hl)
    obtain ⟨n,hn,win⟩ := e.1
    obtain ⟨i,hi,pi⟩ := h.panel_exists hn win
    exact ⟨i,hi,B,(ew _ _).mpr ⟨hj,h.pow.mpr win.1,A,l,ja,sum,e⟩,pi⟩
  obtain ⟨f,ff,ef⟩ := h.least_map M.N q
    (by unfold q Panel Label DigitsRel Enc; zf_form) tot
  let s := fun j B => ∃ i, M.App f j i ∧ M.App W j B ∧ h.Panel i B
  have uniq (j) (hj : M.E j M.N) : ∃ B, M.E B (M.pow h.tape) ∧ s j B ∧
      ∀ C, M.E C (M.pow h.tape) → s j C → C = B := by
    obtain ⟨i,_,fi,un⟩ := ff.2 _ hj
    obtain ⟨B,jb,pi⟩ := (ef _ _ fi).1
    refine ⟨B,((ew _ _).mp jb).2.1,⟨i,fi,jb,pi⟩,?_⟩
    rintro C _ ⟨i',fi',_,pi'⟩
    obtain rfl := un _ fi'
    exact h.panel_eq pi' pi
  obtain ⟨H,fh,eh⟩ := h.function M.N (M.pow h.tape) s
    (by unfold s Panel Label DigitsRel Enc; zf_form) uniq
  refine ⟨H,fh,?_⟩
  intro j A B l ja jb sum
  obtain ⟨hj,_,_,_,wb,_⟩ := (eh _ _).mp jb
  obtain ⟨_,_,A',l',ja',sum',scr⟩ := (ew _ _).mp wb
  obtain rfl := h.app_unique fd ja ja'
  obtain ⟨_,_,_,un⟩ := h.add_total hk hj
  obtain rfl := (un _ sum').trans (un _ sum).symm
  exact scr

end
end IU872.ZF.Ops.Model

