import StakeRoom

/-! Internal bijections between two tagged copies and a double, and
between a tagged word and a word of successor length. -/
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
variable {X Y W U F G B H f g u v x y n p q : V}
include h

theorem st_tag_eq (a : BN M) :
    Room M (h.Tag a.val) (D₂ a).val ∧ Room M (D₂ a).val (h.Tag a.val) := by
  let P := fun x y => x = M.op y M.zero ∨
    ∃ i, x = M.op i (M.succ M.zero) ∧ M.AddTrace a.val i y
  have bits (i : BN M) (hi : i ≺ a) :
      M.E (M.op i.val M.zero) (h.Tag a.val) ∧
      M.E (M.op i.val (M.succ M.zero)) (h.Tag a.val) :=
    ⟨h.op_mem.mpr ⟨hi,h.succ.mpr (.inl h.ord_next)⟩,h.op_mem.mpr ⟨hi,h.ord_next⟩⟩
  have right (i : BN M) (hi : i ≺ a) : a ⊞ i ≺ D₂ a := by
    apply h.st_sle.mp
    rw [← h.st_succ]
    exact (h.st_left a).mpr (h.st_sle.mpr hi)
  have tot (x) (hx : M.E x (h.Tag a.val)) : ∃ y, M.E y (D₂ a).val ∧ P x y ∧
      ∀ v, M.E v (D₂ a).val → P x v → v = y := by
    obtain ⟨i,t,hi,ht,rfl⟩ := h.prod_iff.mp hx
    let j : BN M := ⟨i,(h.nat_props a.property).1 _ hi⟩
    rcases h.coin_case ht with rfl|rfl
    · refine ⟨i,h.st_grow a a _ hi,.inl rfl,?_⟩
      rintro v _ (e|⟨_,e,_⟩)
      · exact (h.op_inj.mp e).1.symm
      · exact (h.succ_ne_zero (h.op_inj.mp e).2.symm).elim
    · refine ⟨_,right j hi,.inr ⟨i,rfl,h.st_trace a j⟩,?_⟩
      rintro v _ (e|⟨_,e,r⟩)
      · exact (h.succ_ne_zero (h.op_inj.mp e).2).elim
      · obtain rfl := (h.op_inj.mp e).1
        exact h.st_val a j r
  obtain ⟨f,ff,ef⟩ := h.function _ _ P (by unfold P AddTrace; zf_form) tot
  have dis (i k y) (b : M.E (M.op y M.zero) (h.Tag a.val))
      (d : M.E (M.op i k) (h.Tag a.val)) (t : M.AddTrace a.val i y) : False := by
    let j : BN M := ⟨i,(h.nat_props a.property).1 _ (h.op_mem.mp d).1⟩
    obtain rfl := h.st_val a j t
    exact h.st_not (a:=a ⊞ j) (b:=a) (h.op_mem.mp b).1 (h.st_grow _ _)
  have inj : M.Injects f (h.Tag a.val) (D₂ a).val := by
    refine ⟨ff,?_⟩
    intro x y v e t
    obtain ⟨hx,_,p⟩ := (ef _ _).mp e
    obtain ⟨hy,_,q⟩ := (ef _ _).mp t
    rcases p with rfl|⟨i,rfl,u⟩ <;> rcases q with rfl|⟨j,rfl,w⟩
    · rfl
    · exact (dis _ _ _ hx hy w).elim
    · exact (dis _ _ _ hy hx u).elim
    · let l : BN M := ⟨i,(h.nat_props a.property).1 _ (h.op_mem.mp hx).1⟩
      let r : BN M := ⟨j,(h.nat_props a.property).1 _ (h.op_mem.mp hy).1⟩
      have eq : l = r := h.st_cancel (Subtype.ext ((h.st_val a l u).symm.trans (h.st_val a r w)))
      exact h.op_inj.mpr ⟨congrArg Subtype.val eq,rfl⟩
  refine ⟨⟨f,inj⟩,h.coin_inverse inj ?_⟩
  intro y hy
  let j : BN M := ⟨y,(h.nat_props (D₂ a).property).1 _ hy⟩
  rcases h.st_lt_or j a with l|l
  · exact ⟨_,(ef _ _).mpr ⟨(bits j l).1,hy,.inl rfl⟩⟩
  obtain ⟨i,eq⟩ := h.st_diff l
  have hi : i ≺ a := by
    apply h.st_sle.mp
    apply (h.st_left a).mp
    rw [h.st_succ,eq]
    exact h.st_sle.mpr hy
  have t := h.st_trace a i
  rw [eq] at t
  exact ⟨_,(ef _ _).mpr ⟨(bits i hi).2,hy,.inr ⟨_,rfl,t⟩⟩⟩

theorem st_tag_four (a : BN M) :
    Room M (h.Tag (h.Tag a.val)) (D₄ a).val ∧
    Room M (D₄ a).val (h.Tag (h.Tag a.val)) :=
  ⟨h.room_join (h.room_tag (h.st_tag_eq a).1) (h.st_tag_eq (D₂ a)).1,
   h.room_join (h.st_tag_eq (D₂ a)).2 (h.room_tag (h.st_tag_eq a).2)⟩

theorem st_word_tag (n : V) :
    Room M (h.Tag (h.space n M.two)) (h.space (M.succ n) M.two) ∧
    Room M (h.space (M.succ n) M.two) (h.Tag (h.space n M.two)) := by
  let P := fun x y => ∃ a b, x = M.op a b ∧ M.Sub a y ∧ M.App y n b
  have tot (x) (hx : M.E x (h.Tag (h.space n M.two))) :
      ∃ y, M.E y (h.space (M.succ n) M.two) ∧ P x y ∧
        ∀ z, M.E z (h.space (M.succ n) M.two) → P x z → z = y := by
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨u,fu,au,ub⟩ := h.dprice_append (h.space_iff.mp ha) hb
    refine ⟨_,h.space_iff.mpr fu,⟨a,b,rfl,au,ub⟩,?_⟩
    rintro v hv ⟨_,_,e,av,vb⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact h.dprice_append_eq (h.space_iff.mp hv) fu (h.space_iff.mp ha) av au vb ub
  obtain ⟨f,ff,ef⟩ := h.function _ _ P (by unfold P Sub; zf_form) tot
  have inj : M.Injects f (h.Tag (h.space n M.two)) (h.space (M.succ n) M.two) := by
    refine ⟨ff,?_⟩
    intro x y z xz yz
    obtain ⟨hx,hz,_,_,rfl,az,zb⟩ := (ef _ _).mp xz
    obtain ⟨hy,_,_,_,rfl,cz,zd⟩ := (ef _ _).mp yz
    have fz := h.space_iff.mp hz
    exact h.op_inj.mpr ⟨h.dprice_sub_eq (h.space_iff.mp (h.op_mem.mp hx).1)
      (h.space_iff.mp (h.op_mem.mp hy).1) fz az cz,h.app_unique fz zb zd⟩
  refine ⟨⟨f,inj⟩,h.coin_inverse inj ?_⟩
  intro y hy
  have fy := h.space_iff.mp hy
  obtain ⟨a,fa,ay⟩ := h.dyadic_restrict (show M.Sub n (M.succ n) from
    fun _ e => h.succ.mpr (.inl e)) fy
  obtain ⟨b,hb,yb,_⟩ := fy.2 _ h.ord_next
  exact ⟨_,(ef _ _).mpr ⟨h.op_mem.mpr ⟨h.space_iff.mpr fa,hb⟩,hy,_,_,rfl,ay,yb⟩⟩

end
end IU872.ZF.Ops.Model

