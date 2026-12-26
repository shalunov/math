import MBV.GlobalCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 950000
noncomputable section
universe u
namespace MixedBV
open Set Order EastonGround

variable {P V J : Type u} [Preorder P]
local notation "B" => PosetRO P

theorem MapAt.restrict_guest {c d : B} {G A H : BooleanSimpleGraph B V}
    {f : V → V → B} (h : MapAt c G H f) (hd : d ≤ c)
    (he : ∀ x y, d ⊓ G.bit x y = d ⊓ A.bit x y) : MapAt d A H f := by
  have e := inf_eq_left.2 hd
  refine ⟨fun x => hd.trans (h.total x),?_,?_,?_⟩
  · intro x i j ne
    simpa only [← inf_assoc,e,inf_bot_eq] using congrArg (d ⊓ ·) (h.unique x i j ne)
  · intro x y i ne
    simpa only [← inf_assoc,e,inf_bot_eq] using congrArg (d ⊓ ·) (h.inj x y i ne)
  · intro x y i j
    let a := d ⊓ f x i ⊓ f y j
    have ha : a ≤ d := inf_le_left.trans inf_le_left
    have eq : a ⊓ G.bit x y = a ⊓ A.bit x y := by
      simpa only [← inf_assoc,inf_eq_left.2 ha] using congrArg (a ⊓ ·) (he x y)
    apply eq.symm.trans
    simpa only [← inf_assoc,e] using congrArg (d ⊓ ·) (h.signs x y i j)

/-- A single guest misses a prescribed family on every condition.
The maximal antichain chooses local counterexamples. Mixing their
edges gives the same counterexample at each refinement of a piece. -/
theorem missed (h : ∀ p : P, ¬ MatrixCover V J p)
    (H : J → BooleanSimpleGraph B V) :
    ∃ G : BooleanSimpleGraph B V, ∀ (j : J) (p : P) (f : V → V → B),
      ¬ MapAt (condition p) G (H j) f := by
  classical
  let D (q : P) := ∃ A : BooleanSimpleGraph B V, ∀ r ≤ q,
    ∀ j : J, ∀ f, ¬ MapAt (condition r) A (H j) f
  have dense : SparseNames.DenseBelow D := by
    intro p
    by_contra hn
    apply h p
    refine ⟨H,?_⟩
    intro G q hq
    by_contra he
    exact hn ⟨q,hq,G,fun r hr j f hf => he ⟨r,hr,j,f,hf⟩⟩
  obtain ⟨C,hC,_,hd,hc⟩ := GlobalCover.partition D dense
  choose A hA using hC
  let G : BooleanSimpleGraph B V :=
    ⟨fun x y => ⨆ a : C, condition a.val ⊓ (A a).bit x y,
      fun x y => iSup_congr fun a => congrArg (condition a.val ⊓ ·) ((A a).symm x y),
      fun x => bot_unique (iSup_le fun a => inf_le_right.trans_eq ((A a).loopless x))⟩
  refine ⟨G,?_⟩
  intro j p f hf
  obtain ⟨a,q,hq,hqa⟩ := hc p
  apply hA a q hqa j f
  apply hf.restrict_guest (condition_mono hq)
  intro x y
  have eq : condition a.val ⊓ G.bit x y = condition a.val ⊓ (A a).bit x y :=
    GlobalCover.on_piece hd (fun b => (A b).bit x y) a
  simpa only [← inf_assoc,inf_eq_left.2 (condition_mono hqa)] using congrArg (condition q ⊓ ·) eq

#print axioms MapAt.restrict_guest
#print axioms missed
end MixedBV
end
