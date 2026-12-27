import StakeTags

/-! At each level the ambient square doubles twice. If this square
injects into the slots then the projected words cannot have price 3. -/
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

theorem st_square_pair : Room M (h.prod (h.prod X M.two) (h.prod X M.two)) (h.prod (h.prod (h.prod X X) M.two) M.two) := by
  apply h.room_rel (fun x y => ∃ a b c d, x = (M.op (M.op a b) (M.op c d)) ∧ y = (M.op (M.op (M.op a c) b) d)) (by zf_form)
  · intro x hx
    obtain ⟨ab,cd,hab,hcd,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hab
    obtain ⟨c,d,hc,hd,rfl⟩ := h.prod_iff.mp hcd
    refine ⟨_,(h.op_mem.mpr ⟨(h.op_mem.mpr ⟨(h.op_mem.mpr ⟨ha,hc⟩),hb⟩),hd⟩),⟨_,_,_,_,rfl,rfl⟩,?_⟩
    rintro y _ ⟨_,_,_,_,e,rfl⟩
    simp only [h.op_inj] at e
    obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := e
    rfl
  · rintro _ _ _ _ _ ⟨_,_,_,_,rfl,rfl⟩ ⟨_,_,_,_,rfl,e⟩
    simp only [h.op_inj] at e
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := e
    rfl

theorem st_tag_shift : Room M (h.prod (h.prod X Y) M.two) (h.prod X (h.prod Y M.two)) := by
  apply h.room_rel (fun x y => ∃ a b c, x = (M.op (M.op a b) c) ∧ y = (M.op a (M.op b c))) (by zf_form)
  · intro x hx
    obtain ⟨ab,c,hab,hc,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hab
    refine ⟨_,(h.op_mem.mpr ⟨ha,(h.op_mem.mpr ⟨hb,hc⟩)⟩),⟨_,_,_,rfl,rfl⟩,?_⟩
    rintro y _ ⟨_,_,_,e,rfl⟩
    simp only [h.op_inj] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    rfl
  · rintro _ _ _ _ _ ⟨_,_,_,rfl,rfl⟩ ⟨_,_,_,rfl,e⟩
    simp only [h.op_inj] at e
    obtain ⟨rfl,⟨rfl,rfl⟩⟩ := e
    rfl

theorem st_tag_move : Room M (h.prod (h.prod X Y) M.two) (h.prod (h.prod X M.two) Y) := by
  apply h.room_rel (fun x y => ∃ a b c, x = (M.op (M.op a b) c) ∧ y = (M.op (M.op a c) b)) (by zf_form)
  · intro x hx
    obtain ⟨ab,c,hab,hc,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hab
    refine ⟨_,(h.op_mem.mpr ⟨(h.op_mem.mpr ⟨ha,hc⟩),hb⟩),⟨_,_,_,rfl,rfl⟩,?_⟩
    rintro y _ ⟨_,_,_,e,rfl⟩
    simp only [h.op_inj] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    rfl
  · rintro _ _ _ _ _ ⟨_,_,_,rfl,rfl⟩ ⟨_,_,_,rfl,e⟩
    simp only [h.op_inj] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    rfl

theorem st_cancel_order : Room M (h.prod X (h.prod Y W)) (h.prod (h.prod Y X) W) := by
  apply h.room_rel (fun x y => ∃ a b c, x = (M.op a (M.op b c)) ∧ y = (M.op (M.op b a) c)) (by zf_form)
  · intro x hx
    obtain ⟨a,bc,ha,hbc,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨b,c,hb,hc,rfl⟩ := h.prod_iff.mp hbc
    refine ⟨_,(h.op_mem.mpr ⟨(h.op_mem.mpr ⟨hb,ha⟩),hc⟩),⟨_,_,_,rfl,rfl⟩,?_⟩
    rintro y _ ⟨_,_,_,e,rfl⟩
    simp only [h.op_inj] at e
    obtain ⟨rfl,⟨rfl,rfl⟩⟩ := e
    rfl
  · rintro _ _ _ _ _ ⟨_,_,_,rfl,rfl⟩ ⟨_,_,_,rfl,e⟩
    simp only [h.op_inj] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    rfl

theorem st_single (nonempty : ∃ y, M.E y Y) (uniq : ∀ x y, M.E x X → M.E y X → x = y) :
    Room M X Y := by
  obtain ⟨y,hy⟩ := nonempty
  obtain ⟨f,ff,_⟩ := h.const_fun X hy
  exact ⟨f,ff,fun _ _ _ u v => uniq _ _ (h.app_mem ff u).1 (h.app_mem ff v).1⟩

theorem st_inhabited (n : V) : ∃ y, M.E y (h.space n M.two) := by
  obtain ⟨y,fy,_⟩ := h.const_fun n h.one_bit
  exact ⟨_,h.space_iff.mpr fy⟩

theorem st_four_words :
    Room M (M.succ (M.succ M.two)) (h.prod (h.space M.two M.two) (h.space M.zero M.two)) := by
  have r : Room M (M.succ M.zero) (h.space M.zero M.two) :=
    h.st_single (h.st_inhabited _) (fun _ _ a b =>
      ((h.succ.mp a).resolve_left h.empty).trans ((h.succ.mp b).resolve_left h.empty).symm)
  have d : (D₄ (S Z)).val = M.succ (M.succ M.two) := by
    rw [h.st_four_s]
    simp only [stFour,stDouble,h.st_zero]
    rfl
  have a := (h.st_tag_four (S Z)).2
  rw [d] at a
  have b := h.room_join (h.room_tag (h.room_tag r))
    (h.room_join (h.room_tag (h.st_word_tag M.zero).1) (h.st_word_tag (M.succ M.zero)).1)
  obtain ⟨v,hv⟩ := h.st_inhabited M.zero
  refine h.room_join (h.room_join a b) ?_
  exact h.room_rel (fun x y => y = M.op x v) (by zf_form)
    (fun _ hx => ⟨_,h.op_mem.mpr ⟨hx,hv⟩,rfl,fun _ _ u => u⟩)
    (fun _ _ _ _ _ u e => (h.op_inj.mp (u.symm.trans e)).1)

theorem st_square_grow
    (low : Room M (h.prod (h.space n M.two) (h.space n M.two)) X)
    (high : Room M d.val (h.prod (h.space M.two M.two) (h.space n M.two)))
    (grow : Room M (h.Tag (h.Tag X)) Y) :
    Room M (h.prod (h.space (M.succ n) M.two) (h.space (M.succ n) M.two)) Y ∧
    Room M (D₂ d).val (h.prod (h.space M.two M.two) (h.space (M.succ n) M.two)) := by
  have k := (h.st_word_tag n).2
  exact ⟨h.room_join (h.room_prod k k) (h.room_join h.st_square_pair
      (h.room_join (h.room_tag (h.room_tag low)) grow)),
    h.room_join (h.st_tag_eq d).2 (h.room_join (h.room_tag high)
      (h.room_join h.st_tag_shift (h.room_prod (h.room_id _) (h.st_word_tag n).1)))⟩

theorem st_no_double (fin : h.DFin X) (ne : ∃ x, M.E x X) (bad : Room M (h.Tag X) X) :
    False := by
  obtain ⟨g,t⟩ := bad
  let P := fun x y => y = M.op x (M.succ M.zero)
  obtain ⟨f,ff,e⟩ := h.function X (h.Tag X) P (by unfold P; zf_form)
    (fun _ hx => ⟨_,h.op_mem.mpr ⟨hx,h.one_bit⟩,rfl,fun _ _ u => u⟩)
  have inj : M.Injects f X (h.Tag X) := by
    refine ⟨ff,?_⟩
    intro i j z a b
    exact (h.op_inj.mp (((e _ _).mp a).2.2.symm.trans ((e _ _).mp b).2.2)).1
  obtain ⟨x,hx⟩ := ne
  obtain ⟨u,w⟩ := h.coin_onto fin inj t (M.op x M.zero)
    (h.op_mem.mpr ⟨hx,h.succ.mpr (.inl h.ord_next)⟩)
  exact h.succ_ne_zero (h.op_inj.mp ((e _ _).mp w).2.2).2.symm

theorem st_price_contra (hn : M.E n M.N)
    (low : Room M (h.prod (h.space n M.two) (h.space n M.two)) X)
    (high : Room M d.val (h.prod (h.space M.two M.two) (h.space n M.two)))
    (fb : h.DFin B)
    (slot : M.Sub X (h.prod B d.val))
    (cap : M.DPrice (M.succ M.two) B (h.space n M.two)) : False := by
  let H := h.space n M.two
  have comp := h.room_join low (h.room_join (h.room_sub slot)
    (h.room_join (h.room_prod (h.room_id B) high) h.st_cancel_order))
  obtain ⟨f,ff⟩ := comp
  have fin := h.df_space (h.df_nat hn)
  have ne := h.st_inhabited n
  have room : Room M H (h.prod (h.space M.two M.two) B) :=
    h.dyadic_cancel (h.df_prod (h.df_space (h.df_nat (h.ind.2 _ (h.ind.2 _ h.ind.1)))) fb) fin ne ff
  exact h.st_no_double fin ne (h.room_join (h.room_tag room) (h.room_join h.st_tag_move
    (h.room_join (h.room_prod (h.st_word_tag M.two).1 (h.room_id B)) (h.dprice_iff.mp cap))))

end
end IU872.ZF.Ops.Model

