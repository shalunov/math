import IU885Donor
/-! Closed positive pieces and their internal prefix traces. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.DiagProb (closedCantor)
variable {A B c f μ X i j m n D r x y : M}

def Trace (A i D : M) := ∀ r, r ∈ₘ D ↔ ∃ x, x ∈ₘ A ∧ Restricts x i r

theorem trace (A i : M) : ∃ D, Trace A i D := by
  obtain ⟨D,d⟩ := separation (power i) (fun r => ∃ x, x ∈ₘ A ∧ Restricts x i r)
    (by iu884_formula)
  exact ⟨D,fun _ => (d _).trans (and_iff_right_of_imp fun ⟨_,_,e⟩ =>
    power_spec.mpr fun _ j => ((e _).mp j).2)⟩

theorem Trace.sub (t : Trace A i D) : Sub D (power i) := by
  intro r hr
  obtain ⟨_,_,u⟩ := (t _).mp hr
  exact power_spec.mpr fun _ k => ((u _).mp k).2

theorem Trace.unique {E : M} (t : Trace A i D) (w : Trace A i E) : D = E :=
  ZF.ext fun _ => (t _).trans (w _).symm

def Solid (A : M) (a : Amount M) :=
  Sub A (power ωₘ) ∧ 0 < a ∧
  (∀ x, Tape x → ¬x ∈ₘ A → ∃ n, n ∈ₘ ωₘ ∧ ∀ y, y ∈ₘ A → ¬Agree n y x) ∧
  ∀ n D, n ∈ₘ ωₘ → Trace A n D → card (power n) ≤ a * card D

theorem direct_image (g : BinaryChart c f) (h : closedCantor X) :
    ∃ A, Sub A (power ωₘ) ∧ Image f A X := by
  obtain ⟨A,p⟩ := back f X
  refine ⟨A,fun _ u => ((p _).mp u).1,fun r => ?_⟩
  constructor
  · intro u
    obtain ⟨x,t⟩ := g.bij.2.2 _ ((g.carrier _).mpr (h.1 _ u))
    exact ⟨x,(p _).mpr ⟨(g.bij.1.val t).1,r,t,u⟩,t⟩
  rintro ⟨x,a,l⟩
  obtain ⟨_,_,j,k⟩ := (p _).mp a
  exact g.bij.1.2.2 _ _ _ j l ▸ k

theorem solid (g : BinaryChart c f) (h : IU822Internal.fairCoin μ)
    (u : closedCantor X) (z : IU822Internal.app μ X x) (p : ¬IU822Internal.zero x) :
    ∃ A a, Image f A X ∧ Solid A a := by
  obtain ⟨A,v,w⟩ := direct_image g u
  obtain ⟨a,pa,ja⟩ := small_recip (cut_agree (IU822Internal.Maximal.cut_of_value h.1 z)) p
  refine ⟨A,a,w,v,pa,?_,?_⟩
  · intro r t e
    obtain ⟨s,l⟩ := g.bij.1.2.1 _ (power_spec.mpr t)
    obtain ⟨n,b,d⟩ := u.2 _ ((g.carrier _).mp (g.bij.1.val l).2)
      (fun j => e ((g.bij.inj.read_image w l).mp j))
    refine ⟨n,nat822.mp b,fun y k m => ?_⟩
    obtain ⟨t',l'⟩ := g.bij.1.2.1 _ (v _ k)
    exact d _ ((g.carrier _).mp (g.bij.1.val l').2)
      ((g.match_iff l' l (nat822.mp b)).mp m) ((w _).mpr ⟨y,k,l'⟩)
  intro n D k t
  obtain ⟨B,b⟩ := make_band n D
  obtain ⟨Y,_,i⟩ := g.bij.inj.image b.sub
  obtain ⟨y,r,_⟩ := h.1.value (g.borel_image (b.borel k) i)
  have sub : Sub X Y := by
    intro s e
    obtain ⟨x,m,l⟩ := (w _).mp e
    exact (i _).mpr ⟨x,(band_read b (power_spec.mp (v _ m))).mpr
      ((t _).mpr ⟨x,m,mem_cap _ _⟩),l⟩
  have j := IU822Internal.Budget.mono (zf822 M) h.1 z r sub
  have eq : (⟨1,a,pa⟩ : Price M) ≤ ⟨card D,card (power n),count_power_pos k⟩ := by
    apply IU822Internal.Fair.Q.not_lt.mp
    exact fun lt => donor_band g h k t.sub b i r
      (price_down (t:=⟨1,a,pa⟩) (cut_agree (IU822Internal.Maximal.cut_of_value h.1 r))
        (j _ (edge_iff.mp ja)) lt.le)
  change 1 * card (power n) ≤ card D * a at eq
  rwa [one_mul,mul_comm] at eq

def Splice (m r x y : M) := ∀ i, i ∈ₘ y ↔ (i ∈ₘ m ∧ i ∈ₘ r) ∨ (¬i ∈ₘ m ∧ i ∈ₘ x)

theorem splice (t : Tape x) (k : m ∈ₘ ωₘ) (r : M) :
    ∃ y, Tape y ∧ Splice m r x y := by
  obtain ⟨y,d⟩ := separation ωₘ (fun i => (i ∈ₘ m ∧ i ∈ₘ r) ∨ (¬i ∈ₘ m ∧ i ∈ₘ x))
    (by iu884_formula)
  exact ⟨y,fun _ h => ((d _).mp h).1,fun i => (d i).trans (and_iff_right_of_imp fun w =>
    w.elim (fun e => nat_sub _ k _ e.1) (fun e => t _ e.2))⟩

theorem Splice.unique {z : M} (p : Splice m r x y) (q : Splice m r x z) : y = z :=
  ZF.ext fun i => (p i).trans (q i).symm

omit [ZF M] in
theorem Splice.outside (h : Splice m r x y) (k : ¬i ∈ₘ m) : i ∈ₘ y ↔ i ∈ₘ x := by
  rw [h]
  tauto
omit [ZF M] in
theorem Splice.inside (h : Splice m r x y) (k : i ∈ₘ m) : i ∈ₘ y ↔ i ∈ₘ r := by
  rw [h]
  tauto

