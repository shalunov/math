import QOClasses
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open IU16410 IU621
namespace IU622Bind
universe u

variable {M : Sets.{u}} {mode : IU622.Mode} {L : IU622.Data M mode}
  {A B P T a b i : M.obj}
namespace Conj
variable (c : Conj L)

theorem inverse_class (h : ZF M) (hi : M.mem i L.κ) (sb : M.sub b L.C) :
    GraphClass L i b ↔ RowClass M c.E i (M.app c.w.g b) := by
  have t := (h.power _ _).mpr sb
  have u := (h.power _ _).mp (c.w.back.2 _ t).1
  rw [c.row_class h hi u,c.w.right _ t]

theorem total (h : ZF M) : M.app c.w.f (Cantor M) = L.C := by
  have v := c.image (Cantor M) (fun _ u => u)
  apply h.ext
  exact fun y => ⟨c.e.image_sub v (fun _ u => u) y,fun hy => (v y).mpr (c.e.onto y hy)⟩

theorem restricted (h : ZF M) (sub : M.sub P (Cantor M)) (eq : c.e.Image P T)
    (u : Tagged M L.κ c.E P A) (v : IU622.Restriction M L.E L.C L.κ T B) :
    ∃ d : Iso M A B, Preserves M A d.f ∧ Preserves M B d.g ∧
      (∀ i a, M.atPair A i a → M.app d.f (M.ordered i a) = M.ordered i (M.app c.w.f a)) ∧
      ∀ i b, M.atPair B i b → M.app d.g (M.ordered i b) = M.ordered i (M.app c.w.g b) := by
  have pa : Paired M B := by
    intro t ht
    obtain ⟨j,_,b,_,_,_,e⟩ := (v _).mp ht
    exact ⟨j,b,e⟩
  apply c.w.tagged h u.paired pa
  · intro j a ha
    exact (h.power _ _).mpr ((u.pair h).mp ha).2.1.sub
  · intro j b hb
    obtain ⟨_,y,hy,cl⟩ := Recipient.restrictionPair L h v hb
    exact (h.power _ _).mpr (graph_sub (L := L) (i := j) ⟨y,c.e.image_sub eq sub _ hy,cl⟩)
  intro j a ha
  have sa := (h.power _ _).mp ha
  rw [u.pair h]
  constructor
  · rintro ⟨hj,cl,x,hx,t⟩
    have w := (c.point hj (sub _ t) sa h).mp ((c.rows h).member h hj cl hx)
    exact (v _).mpr ⟨j,_,_,hj,(eq _).mpr ⟨x,t,rfl⟩,w,rfl⟩
  · intro t
    obtain ⟨hj,y,hy,r⟩ := Recipient.restrictionPair L h v t
    obtain ⟨x,hx,rfl⟩ := (eq y).mp hy
    have k := (c.point hj (sub _ hx) sa h).mpr r
    have cl : RowClass M c.E j a := ⟨_,(c.seq.2 _ hj).2,x,sub _ hx,k⟩
    exact ⟨hj,cl,x,(k _).mpr ⟨sub _ hx,((c.rows h).equiv _ hj).refl _ (sub _ hx)⟩,hx⟩

theorem totals (h : ZF M) (u : Tagged M L.κ c.E (Cantor M) A) :
    ∃ d : Iso M A L.D, Preserves M A d.f ∧ Preserves M L.D d.g ∧
      (∀ i a, M.atPair A i a → M.app d.f (M.ordered i a) = M.ordered i (M.app c.w.f a)) ∧
      ∀ i b, M.atPair L.D i b → M.app d.g (M.ordered i b) = M.ordered i (M.app c.w.g b) := by
  have im := c.image (Cantor M) (fun _ hx => hx)
  rw [c.total h] at im
  exact c.restricted h (fun _ hx => hx) im u L.tagged

end Conj
end IU622Bind
