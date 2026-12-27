import MarkCounts
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {O E G' : V}

/-- Couple uniform samples from A and its instruction subcell B.
The bijection swaps the coordinates over B and fixes the other pairs.
The first digit test before the bijection agrees with the second after
it, except inside the strip (A minus B) times B. -/
structure MarkCoupling (A B D C S E G : V) : Prop where
  diff : M.Diff A B E
  perm : Lists M S (h.prod A B) (h.prod A B)
  invol : ∀ x y, M.App S x y → M.App S y x
  disagree : ∀ x, M.E x G ↔ M.E x (h.prod A B) ∧
    ∃ y, M.App S x y ∧ ¬ (M.E x (h.prod D B) ↔ M.E y (h.prod A C))
  bound : M.Sub G (h.prod E B)
  price : ∀ k, M.DPrice k E A → M.DPrice k G (h.prod A B)

theorem mark_couple (bank : h.MarkBank X Y O l n v A B D C) :
    ∃ S E G, h.MarkCoupling A B D C S E G := by
  let I := h.prod A B
  let swap := fun z t => ∃ a b, z = M.op a b ∧
    ((M.E a B ∧ t = M.op b a) ∨ (¬ M.E a B ∧ t = z))
  obtain ⟨S,ff,se⟩ := h.function I I swap (by unfold swap; zf_form) (by
    intro z hz
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hz
    by_cases u : M.E a B
    · refine ⟨_,h.op_mem.mpr ⟨bank.refine _ hb,u⟩,⟨a,b,rfl,.inl ⟨u,rfl⟩⟩,?_⟩
      rintro t _ ⟨x,y,e,d⟩
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
      exact (d.resolve_right (fun v => v.1 u)).2
    · refine ⟨_,hz,⟨a,b,rfl,.inr ⟨u,rfl⟩⟩,?_⟩
      rintro t _ ⟨x,y,e,d⟩
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
      exact (d.resolve_left (fun v => u v.1)).2)
  have inv (x y) (e : M.App S x y) : M.App S y x := by
    obtain ⟨hx,hy,a,b,rfl,d⟩ := (se _ _).mp e
    rcases d with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact (se _ _).mpr ⟨hy,hx,b,a,rfl,.inl ⟨(h.op_mem.mp hx).2,rfl⟩⟩
    · exact e
  have perm : Lists M S I I := by
    refine ⟨⟨ff,fun _ _ _ a b => h.app_unique ff (inv _ _ a) (inv _ _ b)⟩,?_⟩
    intro y hy
    obtain ⟨x,_,e,_⟩ := ff.2 y hy
    exact ⟨_,inv _ _ e⟩
  obtain ⟨E,diff⟩ := h.sep A (fun x => ¬ M.E x B) (by zf_form)
  obtain ⟨G,ge⟩ := h.sep I (fun x => ∃ y, M.App S x y ∧
    ¬ (M.E x (h.prod D B) ↔ M.E y (h.prod A C))) (by zf_form)
  have bound : M.Sub G (h.prod E B) := by
    intro x hx
    obtain ⟨xi,y,xy,no⟩ := (ge _).mp hx
    obtain ⟨_,_,a,b,rfl,d⟩ := (se _ _).mp xy
    obtain ⟨ha,hb⟩ := h.op_mem.mp xi
    rcases d with ⟨u,rfl⟩|⟨u,rfl⟩
    · apply False.elim
      apply no
      rw [h.op_mem,h.op_mem,bank.oldTest,bank.newTest]
      exact ⟨fun f => ⟨bank.refine _ hb,u,f.1.2⟩,fun f => ⟨⟨ha,f.2.2⟩,hb⟩⟩
    · exact h.op_mem.mpr ⟨(diff _).mpr ⟨ha,u⟩,hb⟩
  refine ⟨S,E,G,diff,perm,inv,ge,bound,?_⟩
  intro k cap
  have pre := h.room_prod (h.room_id (h.space k M.two)) (h.room_sub bound)
  have move := h.room_join pre h.st_cancel_order
  have q := h.room_join (h.ballot_flip E (h.space k M.two)) (h.dprice_iff.mp cap)
  exact h.dprice_iff.mpr (h.room_join move (h.room_prod q (h.room_id B)))

/-- Remove the extra sample from a strip comparison, including an
internal nonstandard number of continuations. -/
theorem mark_strip_iff (bank : h.MarkBank X Y O l n v A B D C)
    (ne : ∃ b, M.E b B) (E k : V) :
    M.DPrice k (h.prod E B) (h.prod A B) ↔ M.DPrice k E A := by
  have da := h.df_sub (h.df_space (h.df_nat bank.size)) bank.base
  have db := h.df_sub da bank.refine
  let W := h.space k M.two
  constructor
  · intro d
    have rearr : Room M (h.prod (h.prod W E) B) (h.prod W (h.prod E B)) := by
      apply h.room_rel (fun x y => ∃ u v b, x = M.op (M.op u v) b ∧ y = M.op u (M.op v b))
        (by zf_form)
      · intro x hx
        obtain ⟨p,b,hp,hb,rfl⟩ := h.prod_iff.mp hx
        obtain ⟨u,v,hu,hv,rfl⟩ := h.prod_iff.mp hp
        refine ⟨_,h.op_mem.mpr ⟨hu,h.op_mem.mpr ⟨hv,hb⟩⟩,⟨u,v,b,rfl,rfl⟩,?_⟩
        rintro _ _ ⟨a,c,e,eq,rfl⟩
        obtain ⟨eq',rfl⟩ := h.op_inj.mp eq
        obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq'
        rfl
      · rintro _ _ _ _ _ ⟨a,b,c,rfl,rfl⟩ ⟨u,v,w,rfl,eq⟩
        obtain ⟨rfl,eq'⟩ := h.op_inj.mp eq
        obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq'
        rfl
    obtain ⟨_,j⟩ := h.room_join rearr (h.dprice_iff.mp d)
    exact h.dprice_iff.mpr (h.dyadic_cancel da db ne j)
  · intro d
    have q := h.room_join (h.ballot_flip E W) (h.dprice_iff.mp d)
    exact h.dprice_iff.mpr (h.room_join h.st_cancel_order (h.room_prod q (h.room_id B)))

end
end IU872.ZF.Ops.Model
