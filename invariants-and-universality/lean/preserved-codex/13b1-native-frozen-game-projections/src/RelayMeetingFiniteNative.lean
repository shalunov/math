import Iteration16410
import RelayMatchedResponseNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {f g n x y : V.obj}

def LeadCausal (V : ZFCModel.{0}) (f : V.obj) : Prop :=
  V.Map f (V.power V.omega) (V.power V.omega) ∧
    ∀ i, V.mem i V.omega → ∀ x y, V.mem x (V.power V.omega) →
      V.mem y (V.power V.omega) →
      (∀ k, V.mem k i → (V.mem k x ↔ V.mem k y)) →
      (V.mem i (V.app f x) ↔ V.mem i (V.app f y))

def ReplyCausal (V : ZFCModel.{0}) (g : V.obj) : Prop :=
  V.Map g (V.power V.omega) (V.power V.omega) ∧
    ∀ i, V.mem i V.omega → ∀ x y, V.mem x (V.power V.omega) →
      V.mem y (V.power V.omega) →
      (∀ k, V.mem k (V.succ i) → (V.mem k x ↔ V.mem k y)) →
      (V.mem i (V.app g x) ↔ V.mem i (V.app g y))

def FiniteMeeting (V : ZFCModel.{0}) (f g n x y : V.obj) : Prop :=
  V.sub x n ∧ V.sub y n ∧
    (∃ a b, V.atPair f y a ∧ V.atPair g x b ∧
      ∀ i, V.mem i n →
        (V.mem i x ↔ V.mem i a) ∧ (V.mem i y ↔ V.mem i b))

theorem FiniteMeeting.bits (h : FiniteMeeting V f g n x y)
    (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g) :
    ∀ i, V.mem i n → (V.mem i x ↔ V.mem i (V.app f y)) ∧
      (V.mem i y ↔ V.mem i (V.app g x)) := by
  obtain ⟨_,_,a,b,r,s,j⟩ := h
  rw [map_at f₀.1 r,map_at g₀.1 s]
  exact j

theorem FiniteMeeting.fromBits (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g)
    (k : V.sub n V.omega) (u : V.sub x n) (v : V.sub y n)
    (h : ∀ i, V.mem i n → (V.mem i x ↔ V.mem i (V.app f y)) ∧
      (V.mem i y ↔ V.mem i (V.app g x))) :
    FiniteMeeting V f g n x y := by
  have xr := (V.laws.power_spec _ _).mpr (fun _ j => k _ (u _ j))
  have yr := (V.laws.power_spec _ _).mpr (fun _ j => k _ (v _ j))
  exact ⟨u,v,_,_,(f₀.1.2 _ yr).2,(g₀.1.2 _ xr).2,h⟩

private theorem add_bit (V : ZFCModel.{0}) (x n : V.obj) (t : Prop) :
    ∃ y, ∀ i, V.mem i y ↔ V.mem i x ∨ (i = n ∧ t) := by
  classical
  by_cases h : t
  · refine ⟨V.sUnion (V.pair x (V.singleton n)), ?_⟩
    intro i
    rw [V.laws.union_spec]
    simp only [V.laws.pair_spec, and_true, h]
    constructor
    · rintro ⟨b,e,p⟩
      rcases e with rfl|rfl
      · exact Or.inl p
      · rcases (V.laws.pair_spec n n i).mp p with e|e <;> exact Or.inr e
    · rintro (i₀|e)
      · exact ⟨x,Or.inl rfl,i₀⟩
      · exact ⟨V.singleton n,Or.inr rfl,(V.laws.pair_spec _ _ _).mpr (Or.inl e)⟩
  · exact ⟨x,fun i => by simp [h]⟩

theorem finiteMeeting_base (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g) :
    FiniteMeeting V f g V.empty V.empty V.empty := by
  apply FiniteMeeting.fromBits f₀ g₀ <;> intro j t <;> exact (V.laws.empty_spec _ t).elim

theorem FiniteMeeting.next (h : FiniteMeeting V f g n x y)
    (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g) (hn : V.mem n V.omega) :
    ∃ u v, FiniteMeeting V f g (V.succ n) u v := by
  have nxt := V.laws.infinity.1.2 _ hn
  have kn := V.omega_ord.1 _ hn
  have ks := V.omega_ord.1 _ nxt
  have rx := (V.laws.power_spec _ _).mpr (fun _ t => kn _ (h.1 _ t))
  have ry := (V.laws.power_spec _ _).mpr (fun _ t => kn _ (h.2.1 _ t))
  obtain ⟨u,hu⟩ := add_bit V x n (V.mem n (V.app f y))
  have su : V.sub u (V.succ n) := by
    intro i p
    exact (V.mem_succ _ _).mpr (((hu _).mp p).elim (fun v => Or.inl (h.1 _ v)) (fun v => Or.inr v.1))
  have ru := (V.laws.power_spec _ _).mpr (fun _ t => ks _ (su _ t))
  obtain ⟨v,hv⟩ := add_bit V y n (V.mem n (V.app g u))
  have sv : V.sub v (V.succ n) := by
    intro i p
    exact (V.mem_succ _ _).mpr (((hv _).mp p).elim (fun v => Or.inl (h.2.1 _ v)) (fun v => Or.inr v.1))
  have rv := (V.laws.power_spec _ _).mpr (fun _ t => ks _ (sv _ t))
  have ux (i) (hi : V.mem i n) : V.mem i u ↔ V.mem i x := by
    rw [hu]
    exact or_iff_left_of_imp (fun q => (not_self V n (q.1 ▸ hi)).elim)
  have vy (i) (hi : V.mem i n) : V.mem i v ↔ V.mem i y := by
    rw [hv]
    exact or_iff_left_of_imp (fun q => (not_self V n (q.1 ▸ hi)).elim)
  refine ⟨u,v,FiniteMeeting.fromBits f₀ g₀ ks su sv ?_⟩
  intro i hi
  rcases (V.mem_succ _ _).mp hi with old|eq
  · have iw := kn _ old
    have ti := V.omega_ord.2.1 n hn i old
    have jis : V.sub (V.succ i) n := by
      intro j a
      rcases (V.mem_succ _ _).mp a with s|rfl
      · exact ti _ s
      · exact old
    have e₀ := f₀.2 i iw y v ry rv (fun k j => (vy _ (ti _ j)).symm)
    have e₁ := g₀.2 i iw x u rx ru (fun k j => (ux _ (jis _ j)).symm)
    exact ⟨(ux _ old).trans ((h.bits f₀ g₀ _ old).1.trans e₀),
      (vy _ old).trans ((h.bits f₀ g₀ _ old).2.trans e₁)⟩
  · subst i
    have e := f₀.2 n hn y v ry rv (fun k j => (vy _ j).symm)
    have hxu : ¬V.mem n x := fun t => not_self V _ (h.1 _ t)
    have hyv : ¬V.mem n y := fun t => not_self V _ (h.2.1 _ t)
    exact ⟨(by rw [hu]; simpa [hxu] using e), (by rw [hv]; simp [hyv])⟩

theorem finite_meeting_every (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g)
    (hn : V.mem n V.omega) : ∃ x y, FiniteMeeting V f g n x y := by
  refine V.induct (push f (V.env g))
    (fun s => ∃ x y, FiniteMeeting V (s 1) (s 2) (s 0) x y) ?_
    ⟨_,_,finiteMeeting_base f₀ g₀⟩ ?_ n hn
  · unfold FiniteMeeting Sets.sub
    sets16410
  · intro k hk ih
    obtain ⟨x,y,h⟩ := ih
    exact h.next f₀ g₀ hk

end IU13B2.Dyadic.InternalTree.Loom
