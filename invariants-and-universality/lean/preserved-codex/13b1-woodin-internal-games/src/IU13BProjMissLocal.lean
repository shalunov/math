import IU13BProjMiss

/-! Uniform continuity in the two Cantor inputs and the Baire witness
for each fixed matrix code. No finiteness argument outside M is used. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {d R r x y a b n s t p q z X Y P Q : M.obj}
variable {F k W i j x' y' a' z' ℓ : M.obj}

def Short (M : ZFCModel.{u}) (o F d i ℓ : M.obj) :=
  ∀ q j, M.mem q F → M.mem j i → M.atPair d q j →
    ∃ n, M.Map q n o ∧ M.sub n ℓ

theorem short_lengths (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F) :
    ∀ i, M.mem i M.omega → ∃ ℓ, M.mem ℓ M.omega ∧ Short M M.omega F d i ℓ := by
  refine M.induct (push M.omega (push F (M.env d)))
    (fun v => ∃ ℓ, M.mem ℓ (v 1) ∧ Short M (v 1) (v 2) (v 3) (v 0) ℓ)
    (by unfold Short; sets16410) ?_ ?_
  · exact ⟨_,M.laws.infinity.1.1,fun _ j _ h => (M.laws.empty_spec j h).elim⟩
  rintro i _ ⟨ℓ,hℓ,ih⟩
  change Short M M.omega F d i ℓ at ih
  change ∃ n, M.mem n M.omega ∧ Short M M.omega F d (M.succ i) n
  by_cases e : ∃ q, M.atPair d q i
  · obtain ⟨q,mq⟩ := e
    have hq := (pair_domain m mq).1
    obtain ⟨n,hn,u⟩ := (w _).mp hq
    obtain ⟨v,hv,l,g⟩ := two_lengths hℓ hn
    refine ⟨v,hv,?_⟩
    intro s j hs hj f
    rcases (M.mem_succ _ _).mp hj with h|rfl
    · obtain ⟨k,t',z⟩ := ih s j hs h f
      exact ⟨k,t',fun _ p' => l _ (z _ p')⟩
    · obtain rfl := inj _ _ hs hq ((map_at m f).trans (map_at m mq).symm)
      exact ⟨n,u,g⟩
  refine ⟨ℓ,hℓ,?_⟩
  intro s j hs hj f
  rcases (M.mem_succ _ _).mp hj with h|rfl
  · exact ih _ _ hs h f
  exact (e ⟨_,f⟩).elim

theorem finite_hit_move (ma : M.Map a M.omega M.omega) (ma' : M.Map a' M.omega M.omega)
    (u : M.Map q n M.omega) (v : M.sub n ℓ)
    (sx : same M ℓ x x') (sy : same M ℓ y y') (ea : extendsAt M ℓ a a')
    (h : Hit M M.omega k r x y a q) : Hit M M.omega k r x' y' a' q := by
  obtain ⟨i,s,t,p,Q,w,j,m,⟨hs,ht,hp,hq⟩,g,l⟩ := h
  have sub : M.sub i ℓ := fun b hb =>
    v _ (pair_domain u (hq _ (m.2.2.2.2.1.2 b hb).2)).1
  exact ⟨i,s,t,p,Q,w,j,m,⟨fun _ e => (sx _ (sub _ e)).symm.trans (hs _ e),
    fun _ e => (sy _ (sub _ e)).symm.trans (ht _ e),
    prefix_lift ma ma' m.2.2.2.1 hp (fun _ e => ea _ (sub _ e)),hq⟩,g,l⟩

theorem bad_local (s : Short M M.omega F d i ℓ)
    (ma : M.Map a M.omega M.omega) (ma' : M.Map a' M.omega M.omega)
    (sx : same M ℓ x x') (sy : same M ℓ y y') (ea : extendsAt M ℓ a a')
    (u : BadTree M F d k r x y a z) (u' : BadTree M F d k r x' y' a' z') :
    same M i z z' := by
  intro j hj
  rw [u.2,u'.2]
  apply exists_congr
  intro q
  apply and_congr_right
  intro hq
  apply and_congr_right
  intro e
  obtain ⟨n,mq,v⟩ := s q j hq hj e
  exact not_congr ⟨finite_hit_move ma ma' mq v sx sy ea,finite_hit_move ma' ma mq v
    (fun _ h => (sx _ h).symm) (fun _ h => (sy _ h).symm) (fun _ h => (ea _ h).symm)⟩

theorem bad_modulus (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F) :
    ∃ G, M.Map G M.omega M.omega ∧ ∀ i, M.mem i M.omega →
      Short M M.omega F d i (M.app G i) := by
  obtain ⟨R,h⟩ := M.relate M.omega M.omega (push M.omega (push F (M.env d)))
    (fun t => Short M (t 2) (t 3) (t 4) (t 0) (t 1)) (by unfold Short; sets16410)
  exact select h (short_lengths w m inj)

end IU13B.ModelBT.Wadge.Projective
