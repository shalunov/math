import NativeMasks1634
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


theorem bit_mask (ik : V.InfiniteCard k) (U : V.obj → Prop) (D : V.obj)
    (L : V.obj → V.obj → Prop) (h : Internal2 V L)
    (b : ∀ p, U p → Narrow V k (L p))
    (F : V.obj → V.obj → V.obj → Prop) (j : Internal3 V F) :
    ∃ m : Mask V k U, ∀ p q, m.Fits p q → ∀ x, V.mem x D → L p x → L q x →
      ∀ i, V.mem i k → (F p x i ↔ F q x i) := by
  obtain ⟨T,t⟩ := V.cartesian k V.two
  obtain ⟨X,d⟩ := V.cartesian D T
  let read := fun p z => res V z = V.one ↔ F p (π₀ V z) (arg V z)
  let support := fun p z => V.mem z X ∧ L p (π₀ V z)
  have e : Internal2 V read := fun i l =>
    (DP.eq (resDF V l) (DF.const _ _)).iff (j i (fieldDF V false l) (argDF V l))
  have s : Internal2 V support := fun i l =>
    (DP.mem l (DF.const _ X)).both (h i (fieldDF V false l))
  have size (p) (hp : U p) : Narrow V k (support p) := by
    obtain ⟨S,z,u⟩ := b _ hp
    obtain ⟨W,w⟩ := V.cartesian S T
    refine ⟨W,product_low w ik z (product_low t ik (V.refl_bound _) (bit_bound ik)),?_⟩
    rintro a ⟨ha,f⟩
    obtain ⟨x,y,_,hy,rfl⟩ := (d _).mp ha
    rw [π₀_pair] at f
    exact (w _).mpr ⟨x,y,u _ f,hy,rfl⟩
  let m : Mask V k U :=
    ⟨X,fun p z => support p z ∧ read p z,fun p z => support p z ∧ ¬read p z,
      fun i l => (s i l).both (e i l),fun i l => (s i l).both (e i l).neg,by
        intro p hp
        obtain ⟨S,z,u⟩ := size _ hp
        exact ⟨⟨_,z,fun _ b => u _ b.1⟩,_,z,fun _ b => u _ b.1⟩,fun _ _ _ a b => b.2 a.2⟩
  refine ⟨m,?_⟩
  intro p q ok x hx u v i hi
  obtain ⟨a,ha,f⟩ : ∃ a, V.mem a V.two ∧ (a = V.one ↔ F p x i) := by
    by_cases p' : F p x i
    · exact ⟨_,(two_tags V).2.1,iff_of_true rfl p'⟩
    · exact ⟨_,(two_tags V).1,iff_of_false (two_tags V).2.2 p'⟩
  have w := (d _).mpr ⟨_,_,hx,(t _).mpr ⟨_,_,hi,ha,rfl⟩,rfl⟩
  have g : read q (V.ordered x (V.ordered i a)) := by
    by_contra no
    apply ok _ w
    · exact ⟨⟨w,by rwa [π₀_pair]⟩,by simpa only [read,res,arg,π₀_pair,π₁_pair] using f⟩
    · exact ⟨⟨w,by rwa [π₀_pair]⟩,no⟩
  simp only [read,res,arg,π₀_pair,π₁_pair] at g
  exact f.symm.trans g

theorem mask_cohen (V : ZFCModel.{0}) (D : V.obj) :
    ∃ m : Mask V V.omega (add V D V.omega).valid, ∀ p q,
      (add V D V.omega).valid p → (add V D V.omega).valid q → m.Fits p q →
      Compatible (add V D V.omega) p q := by
  obtain ⟨X,L,N,h⟩ := signed_grid V D
  refine ⟨⟨X,L,N,h.pos,h.neg,h.small,h.separate⟩,?_⟩
  intro p q i j fit
  by_contra no
  obtain ⟨_,u,l,n⟩ := h.oppose p q i j no
  exact fit _ u l n

end Lock
end
end IU1634.Native
