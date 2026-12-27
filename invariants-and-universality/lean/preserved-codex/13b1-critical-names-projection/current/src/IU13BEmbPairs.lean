import IU13BEmbLogic

/-! Bounded subset tests, unordered pairs, and Kuratowski pairs.
The image of a set need not consist just of images of its members. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X Y j a b c f : M.obj}

theorem Elementary.sub_iff (h : Elementary M X Y j)
    (tx : M.isTrans X) (ty : M.isTrans Y) (ha : M.mem a X) (hb : M.mem b X) :
    M.sub (M.app j a) (M.app j b) ↔ M.sub a b := by
  have p := h.transfer3 (((Emb.member M 3 0).imp (Emb.member M 3 1)).all 3) ha hb hb
  change (∀ z, M.mem z X → M.mem z a → M.mem z b) ↔
    (∀ z, M.mem z Y → M.mem z (M.app j a) → M.mem z (M.app j b)) at p
  exact ⟨fun q z za => p.mpr (fun u _ => q u) z (tx _ ha _ za) za,
    fun q z za => p.mp (fun u _ => q u) z (ty _ (h.1.2 _ ha).1 _ za) za⟩

theorem Elementary.pair (h : Elementary M X Y j)
    (tx : M.isTrans X) (ty : M.isTrans Y) (hab : M.mem (M.pair a b) X) :
    M.app j (M.pair a b) = M.pair (M.app j a) (M.app j b) := by
  have ha := tx _ hab a ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have hb := tx _ hab b ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have p := h.transfer3 (((Emb.member M 3 2).iff
    ((Emb.equal M 3 0).or (Emb.equal M 3 1))).all 3) ha hb hab
  have q : ∀ z, M.mem z Y → (M.mem z (M.app j (M.pair a b)) ↔
      z = M.app j a ∨ z = M.app j b) :=
    p.mp (fun z _ => M.laws.pair_spec _ _ z)
  apply M.laws.ext
  intro z
  rw [M.laws.pair_spec]
  refine ⟨fun m => (q _ (ty _ (h.1.2 _ hab).1 _ m)).mp m,fun k => (q z ?_).mpr k⟩
  rcases k with rfl|rfl
  · exact (h.1.2 _ ha).1
  · exact (h.1.2 _ hb).1

theorem Elementary.ordered (h : Elementary M X Y j)
    (tx : M.isTrans X) (ty : M.isTrans Y) (hab : M.mem (M.ordered a b) X) :
    M.app j (M.ordered a b) = M.ordered (M.app j a) (M.app j b) := by
  have hs := tx _ hab (M.pair a a) ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have hp := tx _ hab (M.pair a b) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  unfold Sets.ordered Sets.singleton at hab ⊢
  rw [h.pair tx ty hab,h.pair tx ty hs,h.pair tx ty hp]

theorem Elementary.atPair_iff (h : Elementary M X Y j)
    (tx : M.isTrans X) (ty : M.isTrans Y) (hf : M.mem f X) (hab : M.mem (M.ordered a b) X) :
    M.atPair (M.app j f) (M.app j a) (M.app j b) ↔ M.atPair f a b := by
  unfold Sets.atPair
  rw [← h.ordered tx ty hab,h.mem_iff hab hf]

theorem Elementary.atPair (h : Elementary M X Y j)
    (tx : M.isTrans X) (ty : M.isTrans Y) (hf : M.mem f X) (p : M.atPair f a b) :
    M.atPair (M.app j f) (M.app j a) (M.app j b) :=
  (h.atPair_iff tx ty hf (tx _ hf _ p)).mpr p

theorem Elementary.fix_sub (h : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (ha : M.mem a X) (hb : M.mem b X) (s : M.sub a b)
    (fb : M.app j b = b) (f : ∀ z, M.mem z b → M.app j z = z) : M.app j a = a := by
  have m := (h.sub_iff tx ty ha hb).mpr s
  rw [fb] at m
  apply M.laws.ext
  intro z
  have e (k : M.mem z b) : M.mem z (M.app j a) ↔ M.mem z a := by
    have q := h.mem_iff (tx _ hb _ k) ha
    rwa [f z k] at q
  exact ⟨fun l => (e (m z l)).mp l,fun l => (e (s z l)).mpr l⟩

end IU13B1.Large
