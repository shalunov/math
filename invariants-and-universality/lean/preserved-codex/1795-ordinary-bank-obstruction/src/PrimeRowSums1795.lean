import PrimeSupports1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {W U₀ E P A₀ D₀ I₀ w F₀ x₀ : S.{u}} {F : Type} [Fintype F] [AddCommGroup F] [One F]
  {k : ℕ} {l : Digit.{u} k → S.{u}}

def SpikeSum (N : Clock O) (E A₀ : S.{u}) (f : Digit.{u} k → S.{u}) :
    List (Digit.{u} k) → S.{u} → Prop
  | [], z => z.Equiv (N.tick 0)
  | i :: s, z => ∃ x, pairSet (f i) x ∈ E ∧ ∃ y, SpikeSum N E A₀ f s y ∧
      pairSet (pairSet x y) z ∈ A₀

theorem sumOn (ne : (1 : F) ≠ 0) (r : CodeSpace V W N F U₀ E P A₀ D₀ I₀)
    (f : Digit.{u} k → S.{u}) (hf : ∀ i, f i ∈ W)
    (inj : ∀ i j, (f i).Equiv (f j) → i = j)
    (s : List (Digit.{u} k)) (nd : s.Nodup) :
    ∃ z ∈ U₀, SpikeSum N E A₀ f s z ∧ ∀ x ∈ W,
      ((∃ i ∈ s, x.Equiv (f i)) → Value N z x (1 : F)) ∧
      ((∀ i ∈ s, ¬x.Equiv (f i)) → Value N z x (0 : F)) := by
  obtain ⟨_,_,hz,z,_,injE,sp,_,sq,_,plus,_⟩ := r
  induction s with
  | nil =>
    exact ⟨_,hz,.refl _,fun x _ => ⟨fun ⟨_,u,_⟩ => by simp at u,fun _ => z x⟩⟩
  | cons i s ih =>
    obtain ⟨hi,u⟩ := List.nodup_cons.mp nd
    obtain ⟨b,hb,g,h⟩ := ih u
    obtain ⟨a,ha,t⟩ := (injE.1.2 _ (hf i)).1
    have d := (sp _ (hf i) _ ha).mp t
    have pair := (prodPair sq).mpr ⟨ha,hb⟩
    obtain ⟨v,hv,mul⟩ := (plus.1.2 _ pair).1
    have e := (onPair (W := W) N (fun x y : F => x + y) ha hb).mp ((plus.2 _ pair _ hv).mp mul)
    refine ⟨_,hv,⟨a,t,b,g,mul⟩,fun x hx => ?_⟩
    have zero (q : ¬x.Equiv (f i)) : Value N a x (0 : F) :=
      .inl ⟨rfl,fun _ _ h => q (groundPair_inj (d.2 _ h)).1⟩
    constructor
    · rintro ⟨j,hj,p⟩
      apply (e x hx 1).mpr
      rcases List.mem_cons.mp hj with rfl|hj
      · refine ⟨1,0,.inr ⟨ne,(PSet.Mem.congr_left (pairSet_congr p (.refl _))).mpr d.1⟩,
          (h _ hx).2 ?_,add_zero _⟩
        intro k hk q
        exact hi (inj _ _ (p.symm.trans q) ▸ hk)
      exact ⟨0,1,zero (fun q => hi (inj _ _ (p.symm.trans q) ▸ hj)),
        (h _ hx).1 ⟨j,hj,p⟩,zero_add _⟩
    intro outside
    exact (e x hx 0).mpr ⟨0,0,zero (outside i (.head _)),
      (h _ hx).2 (fun j hj => outside j (.tail _ hj)),zero_add _⟩

theorem literalRowSum {D₁ : DomainsOn V O Θ K} {I : S.{u}}
    (ne : (1 : F) ≠ 0) (r : CodeSpace V W N F U₀ E P A₀ D₀ I₀)
    (idx : Cells D₁ I W) (hn : N.tick k ∈ I)
    (faces : ∀ a, a ∈ F₀ ↔ pairSet (N.tick k) a ∈ D₁.faces)
    (row : RowFaces V N k Θ F₀ x₀ l) (hw : w ∈ O) :
    ∃ z ∈ U₀, SpikeSum N E A₀ (fun i => cell (N.tick k) (l i) w) (digits k) z ∧
      (∀ i, Value N z (cell (N.tick k) (l i) w) (1 : F)) ∧
      (∀ x ∈ W, (∀ i, ¬x.Equiv (cell (N.tick k) (l i) w)) → Value N z x (0 : F)) := by
  have h (i) := (idx.read _ _ _).mpr ⟨hn,(faces _).mp (row i).1,hw⟩
  have nd : (digits k).Nodup := List.nodup_ofFn_ofInjective (fun _ _ e => congrArg ULift.down e)
  obtain ⟨z,hz,s,t⟩ := sumOn ne r (fun i => cell (N.tick k) (l i) w) h
    (fun _ _ e => digitEq row (groundPair_inj (groundPair_inj e).1).2) (digits k) nd
  refine ⟨z,hz,s,fun i => (t _ (h i)).1 ⟨i,?_,.refl _⟩,
    fun x hx q => (t x hx).2 (fun i _ => q i)⟩
  exact List.mem_ofFn.mpr ⟨i.down,rfl⟩

end IU1795.Ordinary.Transport
end
