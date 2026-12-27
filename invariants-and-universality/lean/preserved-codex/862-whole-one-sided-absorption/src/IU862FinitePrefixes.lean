import C862Receiver

/-! Ordered initial laws for the very same graph and independent law as
in the full sequence clause of §8.6.2. All lengths belong to the model. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862
open IU862.Native IU862.Native.Arithmetic IU862.Native.Iteration
open IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

theorem law_extensionality {X U W : M.obj} (u : Ultra M X U) (w : Ultra M X W)
    (e : ∀ A, M.sub A X → (M.mem A U ↔ M.mem A W)) : U = W :=
  M.ext _ _ fun A =>
    ⟨fun h => (e A (u.sub h)).mp h,fun h => (e A (w.sub h)).mpr h⟩

/-- The witness map fixes the target degree law on every tested set. -/
theorem factor_agreement {L F W laws : M.obj}
    (l : Ultra M (Deg M) L) (f : WitnessBank M F)
    (r : GenuineRepresentingRows M laws W)
    (p : ∀ i : N M, Pushes M (Deg M) L (Deg M) (read M W i.v) (read M F i.v))
    (i : N M) (U : M.obj) (u : Ultra M (Deg M) U)
    (q : Pushes M (Deg M) L (Deg M) U (read M F i.v)) :
    U = read M W i.v := by
  have h := (mapSpace_spec _ _ _).mp (f.2 _ i.ok)
  exact (imageLaw_unique l h u q).trans (imageLaw_unique l h (r.2.2 i).2.1 (p i)).symm

/-- Projection from the complete product excludes a reduction back to
Martin at every stage, even when the length is zero. -/
theorem finite_prefixes {L F W laws : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) (f : WitnessBank M F)
    (r : GenuineRepresentingRows M laws W)
    (p : ∀ i : N M, Pushes M (Deg M) L (Deg M) (read M W i.v) (read M F i.v))
    (s : Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws)) :
    FiniteTensorRoster M (MarginalBank M F L) W ∧
    (∀ A, M.sub A (Arrays M (0 : N M).v) →
      (M.mem A (Marginal M F L 0) ↔ M.mem M.empty A)) ∧
    (∀ n : N M, ExtendLaw M n (Marginal M F L n) (read M W n.v)
      (Marginal M F L (S n))) ∧
    (∀ n : N M, Strict M (Deg M) L (Arrays M n.v) (Marginal M F L n) ∧
      Maps M (Deg M) (Arrays M n.v) (PrefixOnlyGraph M F n) ∧
      Pushes M (Deg M) L (Arrays M n.v) (Marginal M F L n) (PrefixOnlyGraph M F n) ∧
      Pushes M (Arrays M M.omega) (ActualDegreeFull M laws)
        (Arrays M n.v) (Marginal M F L n) (PrefixRestriction M n.v M.omega)) ∧
    ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U (MarginalBank M F L) →
      U = ActualDegreeFull M laws := by
  have fb := represented_factors ad l m r p
  have roster := marginal_bank_roster f l m fb
  obtain ⟨empty,step,_⟩ := actual_finite_marginals f l m fb
  obtain ⟨Q,q,_,_,e,uniq⟩ := printed_determination_by_finite_marginals_8_6_1 ad r
  have eq := finite_tensor_roster_unique q roster
  rw [eq] at e uniq
  refine ⟨roster,empty,step,fun n => ?_,uniq⟩
  have a := e n
  rw [marginal_bank_read] at a
  have proj : Projects M (Arrays M M.omega) (ActualDegreeFull M laws)
      (Arrays M n.v) (Marginal M F L n) :=
    ⟨_,(prefixRestriction_map (nat_sub_omega n)).1,a⟩
  obtain ⟨u,h⟩ := marginal_is_ultra f l n
  have g := (prefixOnly_map f n).1
  exact ⟨⟨u,⟨_,g,h⟩,fun back => s.2.2 (proj.trans back)⟩,g,h,a⟩

/-- A fixed strict constant image is enough to extend a finite witness
list to an internal sequence. The fresh coordinates never enter its prefix. -/
theorem finite_extension {L F : M.obj} (l : Ultra M (Deg M) L) (m : Martin M L)
    (n : N M) (f : Maps M n.v (MapSpace M (Deg M) (Deg M)) F)
    (h : ∀ i : N M, i < n → ∃ U, Strict M (Deg M) L (Deg M) U ∧
      Pushes M (Deg M) L (Deg M) U (read M F i.v)) :
    ∃ G, WitnessBank M G ∧ (∀ i : N M, i < n → read M G i.v = read M F i.v) ∧
      (∀ i : N M, ∃ U, Strict M (Deg M) L (Deg M) U ∧
        Pushes M (Deg M) L (Deg M) U (read M G i.v)) := by
  let d := degree (IU882.blank M)
  have hd : M.mem d (Deg M) := (deg_spec _).mpr ⟨_,rfl⟩
  obtain ⟨c,g,e⟩ := realize (Deg M) (Deg M) (fun _ => d) (V.const d) (fun _ _ => hd)
  obtain ⟨U,u,p⟩ := push_along l g
  have pt (P : M.obj → Prop) : Big M U P ↔ P d := by
    constructor
    · rintro ⟨A,a,k⟩
      obtain ⟨x,hx,y⟩ := l.witness ((push_inv_big l g).mp ((p A (u.sub a)).mp a))
      exact k d (e x hx ▸ y)
    · intro a
      have sub : M.sub (M.pair d d) (Deg M) := by
        intro x hx
        have eq : x = d := or_self_iff.mp ((M.pair_spec _ _ _).mp hx)
        exact eq.symm ▸ hd
      refine ⟨M.pair d d,(p _ sub).mpr ((push_inv_big l g).mpr (l.all ?_)),?_⟩
      · intro x hx
        rw [e x hx,M.pair_spec]
        exact .inl rfl
      · intro x hx
        have eq : x = d := or_self_iff.mp ((M.pair_spec _ _ _).mp hx)
        exact eq.symm ▸ a
  have comm : IU882.Commutes M U := by
    intro H
    simp only [pt]
  have s : Strict M (Deg M) L (Deg M) U :=
    ⟨u,⟨c,g,p⟩,fun back => martin_asymmetric l m (comm.image u l back)⟩
  let row := fun i => if M.mem i n.v then read M F i else c
  have definable : V (base M) row :=
    V.ite ((V.root M).mem (V.const n.v)) ((V.const F).rd (V.root M)) (V.const c)
  obtain ⟨G,a,b⟩ := realize M.omega (MapSpace M (Deg M) (Deg M)) row definable (by
    intro i _
    unfold row
    split
    · exact f.2 _ ‹_›
    · exact (mapSpace_spec _ _ _).mpr g)
  refine ⟨G,a,fun i hi => (b i.v i.ok).trans (ite_eq_left hi),fun i => ?_⟩
  rw [b _ i.ok]
  unfold row
  split
  · exact h i ‹_›
  · exact ⟨U,s,p⟩

end IU862
end
