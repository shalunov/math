import StakeTickets

/-! A parent slot index is below the largest occupied index plus one.
Four tagged copies of this interval fit into the two successor fibers.
Assembling these injections simultaneously gives growth of the whole
slot set, including the empty fibers. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour
variable {T R A C x y n m u v t w z p q s l r : V} {b' : Bool}

variable {X Y H B W : V}

theorem st_ranged (live : h.Stock b' A x y n d c)
    (str : h.StakeStrategy T R b') (tab : h.IsLedger R A) :
    c ≼ d := by
  obtain ⟨a,node,cap⟩ := live
  split at cap
  · have le : c ≼ a ⊞ c := by rw [h.st_comm]; exact h.st_grow _ _
    exact st_trans le (h.st_le (h.st_sle.mp cap))
  · obtain ⟨e,hn,ok,at'⟩ := (tab _ _ _ _ _).mp node.1
    obtain ⟨hx,hy⟩ := str.typed _ _ e
    obtain ⟨a',d',now,_,le⟩ := h.st_live str e hn ok
    obtain ⟨aa,dd⟩ := h.st_at_unique hx hy at' now
    obtain rfl : a = a' := Subtype.ext aa
    obtain rfl : d = d' := Subtype.ext dd
    exact st_trans cap le

theorem st_less (live : h.Stock b' A x y n d c) (le : i ≼ c) :
    h.Stock b' A x y n d i := by
  obtain ⟨a,bud,cap⟩ := live
  refine ⟨a,bud,?_⟩
  split at cap
  · rename_i e
    rw [ite_eq_left e]
    exact st_trans (h.st_ss.mpr ((h.st_left a).mpr le)) cap
  · rename_i e
    rw [ite_eq_right e]
    exact st_trans le cap

def ExtendsBank (M : Ops V) (Y p B : V) :=
  ∀ z, M.E z B ↔ M.E z Y ∧ ∃ q t, z = M.op q t ∧ M.Sub p q

variable (str : h.StakeStrategy T R b') (tab : h.IsLedger R A)
    (book : h.TicketBook b' A W)
include str tab book

theorem st_child_slots (hn : M.E n M.N)
    (slots : Slotted M W (M.succ n) d.val Y) (fp : M.IsFun p n M.two)
    (py : M.Sub p y) (bank : ExtendsBank M Y p B)
    (grow : h.Sprout b' A y n z d c) :
    ∃ g, M.Injects g c.val B ∧
      ∀ i t, M.App g i t → ∃ q, t = M.op q i ∧ M.IsFun q (M.succ n) M.two ∧ M.App q n z := by
  by_cases pos : Z ≺ c
  case neg =>
    have zero := h.st_antisymm ((h.st_lt_or Z c).resolve_left pos) (h.st_zle _)
    subst c
    exact ⟨M.zero,⟨⟨fun _ e => (h.empty e).elim,fun _ e => (h.empty e).elim⟩,
      fun _ _ _ e => (h.empty e).elim⟩,fun _ _ e => (h.empty e).elim⟩
  obtain ⟨u,v,live,sy,vz⟩ := grow pos
  have cd := h.st_ranged live str tab
  obtain ⟨a,bud,_⟩ := show ∃ a : BN M, Bud M A u v (M.succ n) a.val d.val ∧
    (if b' then S (a ⊞ c) ≼ d else c ≼ a) from live
  obtain ⟨q,fq,qv⟩ := h.st_word str tab bud
  have hv := (str.typed _ _ ((tab _ _ _ _ _).mp bud.1).1).2
  have copy (i j) (hi : M.E i (M.succ n)) (ij : M.App v i j) : M.App q i j := by
    obtain ⟨w,_,qw,_⟩ := fq.2 _ hi
    obtain rfl := h.app_unique (h.space_iff.mp hv) (show M.App v i w from qv _ qw) ij
    exact qw
  have pq : M.Sub p q := by
    intro k hk
    obtain ⟨i,j,hi,_,rfl⟩ := fp.1 _ hk
    exact copy i j (h.succ.mpr (.inl hi)) ((sy i hi j).mp (py _ hk))
  have mem (i) (hi : M.E i c.val) : M.E (M.op q i) B := by
    let j : BN M := ⟨i,(h.nat_props c.property).1 _ hi⟩
    have w := (book _ d q j (h.ind.2 _ hn) fq).mpr
      ⟨u,v,h.st_less live (h.st_sle.mpr hi),qv⟩
    exact (bank _).mpr ⟨(slots _).mpr ⟨q,i,rfl,fq,cd _ hi,w⟩,q,i,rfl,pq⟩
  obtain ⟨g,fg,eg⟩ := h.function c.val B (fun i t => t = M.op q i) (by zf_form)
    (fun i hi => ⟨_,mem i hi,rfl,fun _ _ e => e⟩)
  refine ⟨g,⟨fg,?_⟩,fun _ _ e => ⟨q,((eg _ _).mp e).2.2,fq,copy _ _ h.ord_next vz⟩⟩
  intro i j t e f
  exact (h.op_inj.mp (((eg _ _).mp e).2.2.symm.trans ((eg _ _).mp f).2.2)).2

theorem st_grow_slots (hn : M.E n M.N)
    (slots : Slotted M W n d.val X) (kids : Slotted M W (M.succ n) (D₂ d).val Y) :
    Room M (h.Tag (h.Tag X)) Y := by
  apply h.st_glue hn
  · intro z hz
    obtain ⟨p,i,e,f,_⟩ := (slots _).mp hz
    exact ⟨p,i,e,f⟩
  · intro z hz
    obtain ⟨p,i,e,f,_⟩ := (kids _).mp hz
    exact ⟨p,i,e,f⟩
  intro p fp
  by_cases ex : ∃ i, M.App X p i
  case neg =>
    exact ⟨M.zero,fun _ _ _ e => (ex ⟨_,e⟩).elim,fun _ _ e => (h.empty e).elim,
      fun _ _ _ e => (h.empty e).elim⟩
  obtain ⟨j,xj⟩ := ex
  obtain ⟨m,_,xm,max'⟩ := h.st_max d p X ⟨j,(h.st_slot_word slots xj).2.1,xj⟩
  obtain ⟨x,y,live,py⟩ := (book n d p m hn fp).mp (h.st_slot_word slots xm).2.2
  obtain ⟨l,r,lim,left,right⟩ := h.st_branch str tab live
  obtain ⟨B,eb⟩ := h.sep Y (fun z => ∃ q t, z = M.op q t ∧ M.Sub p q) (by unfold Sub; zf_form)
  obtain ⟨f,ff,ef⟩ := h.st_child_slots str tab book hn kids fp py eb left
  obtain ⟨g,fg,eg⟩ := h.st_child_slots str tab book hn kids fp py eb right
  have apart (i j z) (fi : M.App f i z) (gj : M.App g j z) : False := by
    obtain ⟨q,rfl,fq,zero⟩ := ef _ _ fi
    obtain ⟨_,e,_,one⟩ := eg _ _ gj
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact h.succ_ne_zero (h.app_unique fq one zero)
  have u := h.room_sum l r f g ff fg apart
  obtain ⟨w,fw,iw⟩ := h.room_join (h.st_tag_four (S m)).1 (h.room_join (h.room_sub lim) u)
  refine ⟨w,?_,fun _ _ e => (eb _).mp (h.app_mem fw e).2,iw⟩
  intro i a b xi ha hb
  have hi := max' i (h.st_slot_word slots xi).2.1 xi
  obtain ⟨z,_,wz,un⟩ := fw.2 _ (h.op_mem.mpr ⟨h.op_mem.mpr ⟨hi,ha⟩,hb⟩)
  exact ⟨z,wz,un⟩

end
end IU872.ZF.Ops.Model

