import ExactSpectrum16412

/-! Membership formulas for the guest restrictions. All finite products and
word lengths, including nonstandard lengths, are read in the model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

variable {M : ZFCModel.{u}} {G : GroupCode M} {B x p n : M.obj}

def Subtest (N : ZFCModel.{u}) (A m e v B : N.obj) :=
  N.sub B A ∧ N.mem e B ∧
    (∀ a b, N.mem a B → N.atPair v a b → N.mem b B) ∧
    ∀ a b c, N.mem a B → N.mem b B → MulAt N m a b c → N.mem c B

theorem subgroup_test : Subtest M G.carrier G.mul G.id G.inv B ↔ G.subgroup B := by
  constructor
  · rintro ⟨s,h,u,t⟩
    exact ⟨s,h,fun _ a => u _ _ a (G.unary.2 _ (s _ a)).2,
      fun _ _ a b => t _ _ _ a b (prod_graph G (s _ a) (s _ b))⟩
  · rintro ⟨s,h,u,t⟩
    refine ⟨s,h,?_,?_⟩
    · intro _ _ a b
      rw [← map_at G.unary b]
      exact u _ a
    · intro _ _ _ a b c
      rw [← prod_unique G c]
      exact t _ _ a b

def PowerTest (N : ZFCModel.{u}) (o A m e x n : N.obj) :=
  ∃ d f, d = N.succ n ∧ N.Map f d A ∧ N.atPair f o e ∧ N.atPair f n e ∧
    ∀ i, N.mem i n → ∃ j a b, j = N.succ i ∧ N.atPair f i a ∧ N.atPair f j b ∧ MulAt N m a x b

theorem power_test (hx : M.mem x G.carrier) (hn : M.mem n M.omega) :
    PowerTest M M.empty G.carrier G.mul G.id x n ↔ G.powerOne x n := by
  constructor
  · rintro ⟨_,f,rfl,hf,a,b,k⟩
    refine ⟨f,hf,map_at hf a,?_,map_at hf b⟩
    intro i hi
    obtain ⟨_,_,_,rfl,u,v,w⟩ := k i hi
    rw [map_at hf u,map_at hf v]
    exact (prod_unique G w).symm
  · rintro ⟨f,hf,a,k,b⟩
    have ho : M.mem M.empty (M.succ n) := by
      rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|e|e
      · exact (M.mem_succ _ _).mpr (.inr e)
      · exact (M.mem_succ _ _).mpr (.inl e)
      · exact (M.laws.empty_spec _ e).elim
    refine ⟨_,f,rfl,hf,?_,?_,?_⟩
    · rw [← a]
      exact (hf.2 _ ho).2
    · rw [← b]
      exact (hf.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2
    · intro i hi
      have si : M.mem (M.succ i) (M.succ n) := by
        rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 i (M.omega_ord.1 _ hn _ hi)) hn with e|e|e
        · exact (M.mem_succ _ _).mpr (.inr e)
        · exact (M.mem_succ _ _).mpr (.inl e)
        · rcases (M.mem_succ _ _).mp e with h|h
          · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ h)).elim
          · exact (not_self M _ (h ▸ hi)).elim
      have j := hf.2 i ((M.mem_succ _ _).mpr (.inl hi))
      refine ⟨_,_,_,rfl,j.2,(hf.2 _ si).2,?_⟩
      rw [k _ hi]
      exact prod_graph G j.1 hx

def FinTest (N : ZFCModel.{u}) (ω X : N.obj) := ∃ n, N.mem n ω ∧ N.Equinum X n

def GuestTest (N : ZFCModel.{u}) (o ω t d p A m e v : N.obj) :=
  p = o ∨
  ((∀ F, N.sub F A → FinTest N ω F →
      ∃ B, Subtest N A m e v B ∧ N.sub F B ∧ FinTest N ω B) ∧
    (∃ B, CommutatorFormula N A m e v B ∧ N.AtMost B p ∧
      ∀ z y, N.mem z B → N.mem y A → ∃ w, MulAt N m z y w ∧ MulAt N m y z w) ∧
    ∀ x, N.mem x A → (p = t → PowerTest N o A m e x d) ∧
      (¬p = t → PowerTest N o A m e x p))

theorem dGuestTest (N : ZFCModel.{u}) (o w t d p A m e v : Nat) :
    N.D (fun s => GuestTest N (s o) (s w) (s t) (s d) (s p) (s A) (s m) (s e) (s v)) := by
  unfold GuestTest Subtest CommutatorFormula FinTest PowerTest MulAt
  sets16410

def mode (N : ZFCModel.{u}) (p : N.obj) : Guests N :=
  fun G => p = N.empty ∨ literalGuests N p G

theorem guest_test (hp : M.mem p M.omega) :
    GuestTest M M.empty M.omega M.two (M.succ (M.succ M.two)) p G.carrier G.mul G.id G.inv ↔
    mode M p G := by
  unfold mode
  rw [← restricted_eq]
  apply or_congr Iff.rfl
  have four : M.mem (M.succ (M.succ M.two)) M.omega :=
    M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _
      (M.laws.infinity.1.2 _ M.laws.infinity.1.1)))
  constructor
  · rintro ⟨lf,⟨D,hD,size,comm⟩,pw⟩
    obtain ⟨sub,closed⟩ := (commutator_iff (G := G)).mpr hD
    refine ⟨G.carrier,⟨antisymm (M := M) (M.refl_bound _) (M.refl_bound _),?_,
      ⟨D,sub,size,?_,closed⟩,?_⟩⟩
    · intro F s fin
      obtain ⟨B,h,le,b⟩ := lf F s fin
      exact ⟨B,(subgroup_test (G := G)).mp h,le,b⟩
    · intro z hz
      refine ⟨sub.1 _ hz,?_⟩
      intro y hy
      obtain ⟨_,a,b⟩ := comm _ _ hz hy
      exact (prod_unique G a).trans (prod_unique G b).symm
    · intro x hx
      exact ⟨fun h => (power_test (G := G) hx four).mp ((pw _ hx).1 h),
        fun h => (power_test (G := G) hx hp).mp ((pw _ hx).2 h)⟩
  · rintro ⟨_,h⟩
    obtain ⟨D,sub,size,c,closed⟩ := h.classAndDerived
    refine ⟨?_,⟨D,(commutator_iff (G := G)).mp ⟨sub,closed⟩,size,?_⟩,?_⟩
    · intro F s fin
      obtain ⟨B,hB,le,b⟩ := h.locallyFinite F s fin
      exact ⟨B,(subgroup_test (G := G)).mpr hB,le,b⟩
    · intro z y hz hy
      refine ⟨_,prod_graph G (sub.1 _ hz) hy,?_⟩
      rw [(c _ hz).2 _ hy]
      exact prod_graph G hy (sub.1 _ hz)
    · intro x hx
      exact ⟨fun e => (power_test (G := G) hx four).mpr ((h.exponent x hx).1 e),
        fun e => (power_test (G := G) hx hp).mpr ((h.exponent x hx).2 e)⟩

end IU16410.Spectrum
