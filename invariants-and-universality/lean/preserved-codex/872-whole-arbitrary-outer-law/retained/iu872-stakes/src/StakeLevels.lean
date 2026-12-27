import StakeGrow

/-! The two injection bounds are propagated together through the model's
omega. No external finite cardinality is used at any level. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 15000000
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

variable {W X Y B : V}

def StLevel (W n : V) :=
  ∃ d : BN M, ∃ X, Slotted M W n d.val X ∧
    Room M (h.prod (h.space n M.two) (h.space n M.two)) X ∧
    Room M d.val (h.prod (h.space M.two M.two) (h.space n M.two))

theorem st_level_form (W : V) : M.FO (h.StLevel W) := by
  let P := fun n => ∃ d X H F G, M.E d M.N ∧ Slotted M W n d X ∧
    M.Bits n H ∧ M.Cross H H F ∧ M.Cross (h.space M.two M.two) H G ∧ Room M F X ∧ Room M d G
  have eq : h.StLevel W = P := by
    funext n
    apply propext
    constructor
    · rintro ⟨d,X,s,lo,hi⟩
      exact ⟨d.val,X,h.space n M.two,h.prod (h.space n M.two) (h.space n M.two),
        h.prod (h.space M.two M.two) (h.space n M.two),d.property,s,
        fun _ => h.space_iff,fun _ => h.prod_iff,fun _ => h.prod_iff,lo,hi⟩
    · rintro ⟨d,X,H,F,G,hd,s,eh,ef,eg,lo,hi⟩
      obtain rfl : H = h.space n M.two := h.ext fun _ => (eh _).trans h.space_iff.symm
      obtain rfl : F = h.prod (h.space n M.two) (h.space n M.two) :=
        h.ext fun _ => (ef _).trans h.prod_iff.symm
      obtain rfl : G = h.prod (h.space M.two M.two) (h.space n M.two) :=
        h.ext fun _ => (eg _).trans h.prod_iff.symm
      exact ⟨⟨d,hd⟩,X,s,lo,hi⟩
  rw [eq]
  unfold P Slotted Bits Cross Room Injects IsFun
  zf_form

variable (str : h.StakeStrategy T R b') (tab : h.IsLedger R A)
    (book : h.TicketBook b' A W)
include str tab book

theorem st_levels (hn : M.E n M.N) : h.StLevel W n := by
  refine h.nat_ind (h.StLevel W) (h.st_level_form W) ?_ ?_ hn
  · let d := S (S (S (S Z)))
    obtain ⟨X,s⟩ := h.st_slots W M.zero d.val
    have fp : M.IsFun M.zero M.zero M.two :=
      ⟨fun _ e => (h.empty e).elim,fun _ e => (h.empty e).elim⟩
    obtain ⟨x,y,live⟩ := h.st_root str tab
    have w := (book _ d _ Z h.ind.1 fp).mpr ⟨x,y,live,fun _ e => (h.empty e).elim⟩
    have nonempty : ∃ z, M.E z X := ⟨_,(s _).mpr
      ⟨_,_,rfl,fp,h.ord_zero (S (S (S Z))).property,w⟩⟩
    refine ⟨d,X,s,h.st_single nonempty ?_,h.st_four_words⟩
    intro i j hi hj
    have uniq (u v) (hu : M.E u (h.space M.zero M.two)) (hv : M.E v (h.space M.zero M.two)) :
        u = v := h.fun_ext (h.space_iff.mp hu) (h.space_iff.mp hv) (fun _ e => (h.empty e).elim)
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hi
    obtain ⟨c,e,hc,he,rfl⟩ := h.prod_iff.mp hj
    exact h.op_inj.mpr ⟨uniq _ _ ha hc,uniq _ _ hb he⟩
  · rintro i hi ⟨d,X,s,lo,up⟩
    obtain ⟨Y,u⟩ := h.st_slots W (M.succ i) (D₂ d).val
    exact ⟨D₂ d,Y,u,h.st_square_grow lo up (h.st_grow_slots str tab book hi s u)⟩

omit book in
theorem st_large (hn : M.E n M.N) (bank : StBank M A n B) :
    ¬ M.DPrice (M.succ M.two) B (h.space n M.two) := by
  intro cap
  obtain ⟨W,w⟩ := h.st_tickets b' A
  obtain ⟨d,X,s,lo,up⟩ := h.st_levels str tab w hn
  have fin := h.df_sub (h.df_space (h.df_nat hn)) (show M.Sub B (h.space n M.two)
    from fun _ e => h.space_iff.mpr ((bank _).mp e).1)
  apply h.st_price_contra hn lo up fin _ cap
  intro z hz
  obtain ⟨p,i,rfl,fp,hi,a⟩ := (s _).mp hz
  obtain ⟨x,y,⟨j,bud,_⟩,py⟩ := (w _ d p ⟨i,(h.nat_props d.property).1 _ hi⟩ hn fp).mp a
  exact h.op_mem.mpr ⟨(bank _).mpr ⟨fp,x,y,j.val,d.val,bud,py⟩,hi⟩

end
end IU872.ZF.Ops.Model

