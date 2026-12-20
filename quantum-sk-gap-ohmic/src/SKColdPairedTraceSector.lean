module
public import SKColdPairedTraceMass
public import SKColdCurrentReach

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators ENNReal Classical
namespace SKCold.Current

variable {T L R V W U : Type}

def natParity [Fintype U] (src dst : U → V) (m : U → ℕ) : V → Parity :=
  parity src dst (fun e => (m e : Parity))

theorem natParity_add [Fintype U] (src dst : U → V) (m n : U → ℕ) :
    natParity src dst (m+n)=natParity src dst m+natParity src dst n := by
  have he : (fun e => ((m+n) e : Parity)) =
      (fun e => (m e : Parity))+(fun e => (n e : Parity)) := by
    funext e
    simp [Pi.add_apply]
  unfold natParity
  rw [he,parity_add]

def embedCurrent (f : T ↪ U) (a : T → ℕ) : U → ℕ := slotOverlay f a 0

def otherCurrent (f : T ↪ U) (m : U → ℕ) : U → ℕ := slotOverlay f 0 m

theorem slotOverlay_add (f : T ↪ U) (a : T → ℕ) (m : U → ℕ) :
    slotOverlay f a m=otherCurrent f m+embedCurrent f a := by
  funext e
  by_cases h : e∈Set.range f
  · obtain ⟨t,rfl⟩ := h
    simp [otherCurrent,embedCurrent,Pi.add_apply,slotOverlay_at]
  · simp [otherCurrent,embedCurrent,Pi.add_apply,slotOverlay_off _ _ _ _ h]

theorem natParity_embed [Fintype U] [Fintype T] (src dst : U → V)
    (f : T ↪ U) (a : T → ℕ) :
    natParity src dst (embedCurrent f a)=natParity (src ∘ f) (dst ∘ f) a := by
  let s := (Finset.univ : Finset T).map f
  have hs (e : U) : e∈s ↔ e∈Set.range f := by simp [s]
  funext v
  unfold natParity parity
  rw [←Finset.sum_add_sum_compl s]
  have h : (∑ e∈sᶜ, (↑(embedCurrent f a e) : Parity)*endpointParity (src e) (dst e) v)=0 := by
    apply Finset.sum_eq_zero
    intro e he
    have hn : e∉Set.range f := fun h => Finset.mem_compl.mp he ((hs e).mpr h)
    simp [embedCurrent,slotOverlay_off _ _ _ _ hn]
  rw [h,add_zero,show s=(Finset.univ : Finset T).map f from rfl,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  change (↑(slotOverlay f a 0 (f e)) : Parity) * endpointParity (src (f e)) (dst (f e)) v =
    (↑(a e) : Parity) * endpointParity (src (f e)) (dst (f e)) v
  rw [slotOverlay_at]

theorem natParity_overlay [Fintype U] [Fintype T] (src dst : U → V)
    (f : T ↪ U) (a : T → ℕ) (m : U → ℕ) :
    natParity src dst (slotOverlay f a m) =
      natParity src dst (otherCurrent f m) + natParity (src ∘ f) (dst ∘ f) a := by
  rw [slotOverlay_add,natParity_add,natParity_embed]

section Sector
variable [Fintype L] [Fintype R] [Fintype T]

def PairedTrace.source (D : PairedTrace T L R) (lSrc lDst : L → V) (rSrc rDst : R → W)
    (A : V → Parity) (B : W → Parity) (u : UpCount D.cap) : Prop :=
  natParity lSrc lDst (D.build u).1=A ∧ natParity rSrc rDst (D.build u).2=B

omit [Fintype R] in
theorem PairedTrace.upColorParity (D : PairedTrace T L R) (lSrc lDst : L → V)
    (c : Copies D.cap → Parity) :
    natParity lSrc lDst (D.build (upCount D.cap c)).1 =
      natParity lSrc lDst (otherCurrent D.left D.leftRest) +
        parity ((lSrc ∘ D.left) ∘ Sigma.fst : Copies D.cap → V)
          ((lDst ∘ D.left) ∘ Sigma.fst) c := by
  change natParity lSrc lDst
    (slotOverlay D.left (orbitCurrent D.cap c) D.leftRest)=_
  rw [natParity_overlay]
  exact congrArg (fun f => natParity lSrc lDst (otherCurrent D.left D.leftRest)+f)
    (parity_orbitCurrent (lSrc ∘ D.left) (lDst ∘ D.left) D.cap c)

omit [Fintype L] in
theorem PairedTrace.downColorParity (D : PairedTrace T L R) (rSrc rDst : R → W)
    (c : Copies D.cap → Parity) :
    natParity rSrc rDst (D.build (upCount D.cap c)).2 =
      natParity rSrc rDst (otherCurrent D.right D.rightRest) +
        parity ((rSrc ∘ D.right) ∘ Sigma.fst : Copies D.cap → W)
          ((rDst ∘ D.right) ∘ Sigma.fst) (complement c) := by
  have h : (fun t => D.cap t-(upCount D.cap c t:ℕ))=orbitCurrent D.cap (complement c) :=
    funext fun t => (complement_current (upCount D.cap c) (fun _ => rfl) t).symm
  change natParity rSrc rDst
    (slotOverlay D.right (fun t => D.cap t-(upCount D.cap c t:ℕ)) D.rightRest)=_
  rw [h,natParity_overlay]
  exact congrArg (fun f => natParity rSrc rDst (otherCurrent D.right D.rightRest)+f)
    (parity_orbitCurrent (rSrc ∘ D.right) (rDst ∘ D.right) D.cap (complement c))

/-- Exact sector equality for the unrestricted pair of original currents on
one realized covering transcript, conditional only on its actual matched
lifted path. It includes the unqueried edges as unchanged parity offsets. -/
theorem PairedTrace.weightedSectorSwitch
    (D : PairedTrace T L R) (J : L → ℝ) (K : R → ℝ)
    (hJ : ∀ t, J (D.left t)=K (D.right t))
    (lSrc lDst : L → V) (rSrc rDst : R → W) (π : V → W)
    (hsrc : rSrc ∘ D.right=π ∘ lSrc ∘ D.left)
    (hdst : rDst ∘ D.right=π ∘ lDst ∘ D.left)
    {a z : V}
    (walk : CopyWalk ((lSrc ∘ D.left) ∘ Sigma.fst : Copies D.cap → V)
          ((lDst ∘ D.left) ∘ Sigma.fst) a z)
    (A : V → Parity) (B : W → Parity) :
    D.filteredMass J K (D.source lSrc lDst rSrc rDst A B) =
      D.filteredMass J K (D.source lSrc lDst rSrc rDst
        (A+endpointParity a z) (B+endpointParity (π a) (π z))) := by
  let src := (lSrc ∘ D.left) ∘ (Sigma.fst : Copies D.cap → T)
  let dst := (lDst ∘ D.left) ∘ (Sigma.fst : Copies D.cap → T)
  let U0 := natParity lSrc lDst (otherCurrent D.left D.leftRest)
  let D0 := natParity rSrc rDst (otherCurrent D.right D.rightRest)
  let X := fun (A : V → Parity) (B : W → Parity) =>
    {c : Copies D.cap → Parity // D.source lSrc lDst rSrc rDst A B (upCount D.cap c)}
  let Y := fun (A : V → Parity) (B : W → Parity) =>
    {c : Copies D.cap → Parity // U0+parity src dst c=A ∧
      D0+parity (π ∘ src) (π ∘ dst) (complement c)=B}
  have hh (A' : V → Parity) (B' : W → Parity) (c : Copies D.cap → Parity) :
      D.source lSrc lDst rSrc rDst A' B' (upCount D.cap c) ↔
        U0+parity src dst c=A' ∧ D0+parity (π ∘ src) (π ∘ dst) (complement c)=B' := by
    unfold PairedTrace.source
    rw [D.upColorParity,D.downColorParity,hsrc,hdst]
    rfl
  let E := fun A' B' => (show X A' B' ≃ Y A' B' from
    { toFun := fun c => ⟨c.val,(hh A' B' c.val).mp c.property⟩
      invFun := fun c => ⟨c.val,(hh A' B' c.val).mpr c.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl })
  have hEq : X A B ≃ X (A+endpointParity a z) (B+endpointParity (π a) (π z)) :=
    (E A B).trans ((fixed_offsets_source_equiv π walk A U0 B D0).trans (E _ _).symm)
  rw [D.filteredMass_eq_color J K hJ,D.filteredMass_eq_color J K hJ]
  exact congrArg (fun n : ℕ => (n:ℝ)*D.commonWeight J K) (Nat.card_congr hEq)

end Sector
end SKCold.Current
end

#print axioms SKCold.Current.natParity_overlay
#print axioms SKCold.Current.PairedTrace.weightedSectorSwitch
