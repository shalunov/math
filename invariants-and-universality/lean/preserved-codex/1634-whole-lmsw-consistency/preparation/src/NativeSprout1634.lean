import NativeBareLayer1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {x j y : V.obj}

theorem sprout (ik : V.InfiniteCard k) (n : V.Next k K)
    (a : (rows V T B K).valid p) (h : V.mem i T) (e : V.mem x B)
    (u : ∀ j, ¬V.atPair (π₁ V p) j x) :
    ∃ q, Refines (rows V T B K) q p ∧
      ∀ z, V.mem z (π₁ V q) ↔ V.mem z (π₁ V p) ∨ z = V.ordered i x := by
  let d := V.singleton i
  let s := V.singleton (V.ordered i x)
  have m := row_data ik n a
  have g : Data V T B k d s := by
    refine ⟨fun _ t => (V.singleton_iff_mem _ _).mp t ▸ h,finite_low (V.finite_single _) ik,
      ?_,finite_low (V.finite_single _) ik⟩
    intro z hz
    exact ⟨_,_,(V.singleton_iff_mem _ _).mpr rfl,e,(V.singleton_iff_mem _ _).mp hz⟩
  have l : V.sub (π₁ V p) (join V (π₁ V p) s) := fun _ t => (join_iff _ _ _ _).mpr (.inl t)
  refine ⟨_,⟨valid_row ik n (m.join ik g),a,_,_,_,_,rfl,row_eq a,
    fun _ t => (join_iff _ _ _ _).mpr (.inl t),l,?_⟩,?_⟩
  · intro b c _ _ ne y _
    have f {j} (w : V.atPair s j y) : j = i ∧ y = x :=
      ordered_inj (M:=V) ((V.singleton_iff_mem _ _).mp w)
    refine ⟨?_,fun t => ⟨l _ t.1,l _ t.2⟩⟩
    rintro ⟨b',c'⟩
    rcases (join_iff _ _ _ _).mp b' with o|o <;> rcases (join_iff _ _ _ _).mp c' with t|t
    · exact ⟨o,t⟩
    · exact (u _ ((f t).2 ▸ o)).elim
    · exact (u _ ((f o).2 ▸ t)).elim
    exact (ne ((f o).1.trans (f t).1.symm)).elim
  intro z
  rw [π₁_pair,join_iff,V.singleton_iff_mem]

abbrev band (V : ZFCModel.{0}) (p : V.obj) := π₁ V (π₁ V p)

theorem plant (hp : (block v).valid p) (hi : V.mem i v.c) (hx : V.mem x V.omegaTwo)
    (u : ∀ j, ¬V.atPair (π₁ V (π₀ V p)) j x) :
    ∃ q, Refines (block v) q p ∧ V.atPair (band V q) i x := by
  obtain ⟨o,l,_,sub⟩ := unpack hp
  obtain ⟨q,a,c⟩ := sprout (inf_one V) V.laws.omegaTwo_spec o hi hx u
  obtain ⟨r,b,d⟩ := sprout (omegaInf V) V.laws.omegaOne_spec l hi hx
    (fun j h => u j (sub _ h))
  refine ⟨_,refine_pair a b hp (fun t h => (c _).mpr (((d _).mp h).imp_left (sub _))),?_⟩
  unfold band
  rw [π₁_pair]
  exact (d _).mpr (.inr rfl)

theorem escape_slot (hp : (block v).valid p) (hi : V.mem i v.c)
    (b : V.mem B V.omegaTwo) {F : V.obj}
    (m : V.Map F V.omegaTwo V.omegaTwo) (j : V.InjOn F V.omegaTwo) :
    ∃ q, Refines (block v) q p ∧ ∃ y, V.mem y V.omegaTwo ∧
      ¬V.mem (V.app F y) B ∧ V.atPair (band V q) i (V.app F y) := by
  have c := row_data (inf_one V) V.laws.omegaTwo_spec (unpack hp).1
  obtain ⟨S,s,n⟩ := image_sub (fieldDF V true) _ V.omegaTwo (by
    intro t ht
    obtain ⟨_,_,_,u,rfl⟩ := c.edge _ ht
    change V.mem (π₁ V _) _
    rwa [π₁_pair])
  have sz := join_bound (inf_one V) (next_low V.laws.omegaTwo_spec b)
    (IU16410.ZFCModel.trans n c.size)
  obtain ⟨y,hy,l⟩ : ∃ y, V.mem y V.omegaTwo ∧ ¬ V.mem (V.app F y) (join V B S) := by
    by_contra no
    have a : V.AtMost V.omegaTwo (join V B S) := ⟨F,⟨m.1,
      fun _ h => ⟨Classical.byContradiction fun e => no ⟨_,h,e⟩,(m.2 _ h).2⟩⟩,j⟩
    exact smaller V.laws.omegaTwo_spec.1 V.laws.omegaTwo_spec.2.1 (IU16410.ZFCModel.trans a sz)
  obtain ⟨q,r,t⟩ := plant hp hi (m.2 _ hy).1 fun _ h =>
    l ((join_iff _ _ _ _).mpr (.inr ((s _).mpr ⟨_,h,π₁_pair _ _ _⟩)))
  exact ⟨q,r,_,hy,fun h => l ((join_iff _ _ _ _).mpr (.inl h)),t⟩
end Lock
end
end IU1634.Native
