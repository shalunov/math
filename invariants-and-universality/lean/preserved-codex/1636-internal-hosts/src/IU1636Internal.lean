import IU1636ArbitraryFailures

/-! The host consequences established on the retained §16.3.6 iteration.
Operation factorization does not assert a tensor or group embedding.
The complete variety dichotomy proved here is for semigroups with zero. -/
noncomputable section
namespace IU.Model1636.Hosts
open Steps Cardinal EastonGround IU1632 IU1633 IU1633.Names IU1645
open EastonBV EastonBV.Name LockedRows
variable {A : Type} [CompleteBooleanAlgebra A] {L : Ladder} {W : Name A}

structure Tables (W : Name A) (r : V → RealName A) : Prop where
  bijective : Bijection r
  faithful : ∀ p : A, ∀ x y : Point A,
    p ≤ x.agree y ↔ Agree p (realOfColor r x) (realOfColor r y)
  square : ∃ F : Operation A (Fin 2), F.run = readRows (test W) ∧
    (∀ p : A, ∀ M : GroupName A lam, M.Laws p →
      Factor F r p (fun q x => M.has q (x 0) ∧ M.has q (x 1)) (fun x => M.mul (x 0) (x 1))) ∧
    ∃ H : WeakHost A (Fin 2) lam,
      (∀ x, realOfColor r (H.run x) = readRows (test W) (fun i => realOfColor r (x i))) ∧
      ∀ t : Square → Point A, ∃ g : Lab A (Fin 2) lam lam,
        ∀ u : Square, H.run (fun i => g i (u i)) = t u
  finite : ∀ n : ℕ, ∃ F : Operation A (Fin (n+1)),
    (∀ m, ∃ K : Name A, sub K (space A (Fin (n+1))) = ⊤ ∧
      Borel (test (I := Fin (n+1)) K) ∧ (∀ x, test K x = F.run x m) ∧
      universalTruth (X := fun _ => V) (fun i (x : Fin (n+1) → V) => x i) K = ⊤) ∧
    (∀ p : A, ∀ T : TensorName A (Fin (n+1)) lam, T.Laws p →
      Factor F r p T.typed T.op) ∧
    ∃ H : WeakHost A (Fin (n+1)) lam,
      (∀ x, realOfColor r (H.run x) = F.run (fun i => realOfColor r (x i))) ∧
      ∀ t : (Fin (n+1) → V) → Point A, ∃ g : Lab A (Fin (n+1)) lam lam,
        ∀ u, H.run (fun i => g i (u i)) = t u

theorem tables (h : ModelData A L W) : ∃ r, Tables W r := by
  obtain ⟨r,H,hr,_,_⟩ := h.square
  obtain ⟨F,hF⟩ := binary h.test
  obtain ⟨K,hK,hw⟩ := all_weak F hr
  refine ⟨r,hr,fun _ _ _ => ⟨paste_congr r,paste_reflect hr⟩,
    ⟨F,hF,fun _ M hM => group_factor F r M hM,K,?_,hw⟩,fun n => ?_⟩
  · rw [← hF]
    exact hK
  · obtain ⟨G⟩ := finite_operations h.test n
    exact ⟨G,bits_named G,fun _ T hT => tensor_factor G r T hT,all_weak G hr⟩

structure Cases (L : Ladder) (W : Name A) : Prop where
  data : ModelData A L W
  tables : ∃ r, Tables W r
  all_sizes : ∀ E : Semi.Theory A, Semi.bad E = Semi.unboundedBad E
  semigroups : ∀ E : Semi.Theory A,
    (Semi.bad E = ⊥ ↔ Semi.Triple E) ∧ Semi.Positive E ∧ Semi.Negative E

open IU.Root.Ch17.JointGroups.Boundary in
theorem Cases.checked_equations (h : Cases L W) (E : Set (Word × Word)) :
    (TripleLaw.{0} E → ∃ H : Semi A, ∃ z, H.Models ⊤ (Semi.checked E) z ∧
      ∀ p, ⊥ < p → ∀ G : Semi A, ∀ o, G.Models p (Semi.checked E) o →
        ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ f, G.Embeds H q f ∧ q ≤ (f o).agree z) ∧
    (¬TripleLaw.{0} E → (Semi.external (Semi.checked E : Semi.Theory A)).Exact theta) := by
  obtain ⟨_,⟨H,z,hH,hf⟩,hn⟩ := h.semigroups (Semi.checked E)
  have g := Semi.checked_row E (h.all_sizes _) hn
  exact ⟨fun ht => ⟨H,z,hH,fun p hp => hf _ hp (by rw [g.1 ht,compl_bot]; exact le_top)⟩,g.2⟩

variable {g : IU1635.Gates theta nu}

theorem on_product (gch : GroundGCH) (hc : g.Closed) (hcc : g.CC)
    (hi : Intermediate (PosetRO g.Full) L)
    {F : Table g.Full} {e : Roster} (hchain : IU1635.CC (Pair F e) lam)
    (hsize : #(Pair F e) ≤ theta)
    {W : Name (PosetRO (Pair F e))} (h : ModelData (PosetRO (Pair F e)) L W) :
    Cases L W := by
  have hp : Protects g.Full V nu := Eq.mp
    (congrArg (fun k => Protects g.Full (DeltaCount.Stage k) nu) succ_nu)
    (full_protects_gch isRegular_aleph_one gch hcc)
  exact ⟨h,tables h,Semi.arbitrary_size (full_closed isRegular_aleph_one hc) hp
    hi.2.2.2.2.1 hchain h,fun E =>
    ⟨Semi.bad_iff E,Semi.positive_host h.test h.square E,
      Semi.negative_hosts (locked_hyp gch) (full_closed isRegular_aleph_one hc)
        hp hi.2.2.2.2.1 hsize hchain h.powerNu E⟩⟩

theorem retained (gch : GroundGCH) [Nonempty g.Full] (hc : g.Closed) (hcc : g.CC)
    (hu : IU1635.Universal g.Full (Order.succ nu) g.host)
    (hi : Intermediate (PosetRO g.Full) L) :
    ∃ (F : Table g.Full) (e : Roster), Wins F ∧ Function.Surjective e ∧
      Nontrivial (PosetRO (Pair F e)) ∧ IU1635.Preserves (Pair F e) ∧
      IU1635.CC (Pair F e) lam ∧ #(Pair F e) ≤ theta ∧
      ∃ W : Name (PosetRO (Pair F e)), Cases L W := by
  obtain ⟨F,e,hw,he,nt,hpr,hchain,hsize,W,h⟩ := Steps.continue_graph gch hc hcc hu hi
  exact ⟨F,e,hw,he,nt,hpr,hchain,hsize,W,on_product gch hc hcc hi hchain hsize h⟩

theorem successive_cases (gch : GroundGCH) :
    ∃ (g : IU1635.Gates theta nu) (L : Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧ Intermediate (PosetRO g.Full) L ∧
      ∃ (F : Table g.Full) (e : Roster), Wins F ∧ Function.Surjective e ∧
        Nontrivial (PosetRO (Pair F e)) ∧ IU1635.Preserves (Pair F e) ∧
        IU1635.CC (Pair F e) lam ∧ #(Pair F e) ≤ theta ∧
        ∃ W : Name (PosetRO (Pair F e)), Cases L W := by
  obtain ⟨g,L,hn,hs,hz,hc,hcc,hu,hi,F,e,hw,he,nt,hpr,hchain,hsize,W,h⟩ := Steps.successive gch
  exact ⟨g,L,hn,hs,hz,hc,hcc,hu,hi,F,e,hw,he,nt,hpr,hchain,hsize,W,
    on_product gch hc hcc hi hchain hsize h⟩

end IU.Model1636.Hosts
