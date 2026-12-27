import TernaryPresentation1636

/-! The printed bounded tensor problem T₂[3] on the final ordinal.
This variant requires a standard Borel host even for the minimum. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open Binary (Two local_laws)
open Steps IU1632 IU1633 IU1645 Cardinal
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  {G : GroupName A lam} {T : Two A}
  (F : Operation A (Fin 2)) {r : V → RealName A} (hr : Bijection r)

def Bounded (T : Two A) (p : A) : Prop :=
  T.Laws p ∧ (∀ i, (T.input i).exponent p 3) ∧ T.output.exponent p 3

theorem three_iff (hg : G.abelian p) : Elementary G p ↔ G.exponent p 3 := by
  have h2 (b) (hb : b ≤ p) (x) (hx : G.has b x) :
      b ≤ (G.power x 2).agree (G.mul x x) :=
    hg.1.mul_congr _ hb _ _ _ _ (hg.1.mul_mem _ hb _ _ (hb.trans hg.1.unit_mem) hx) hx
      (hg.1.left _ hb _ hx) (refl _ _)
  have h (b) (hb : b ≤ p) (x) (hx : G.has b x) :
      b ≤ (G.power x 3).agree (G.mul (G.mul x x) x) :=
    hg.1.mul_congr _ hb _ _ _ _
      (hg.1.mul_mem _ hb _ _ (hg.1.mul_mem _ hb _ _ (hb.trans hg.1.unit_mem) hx) hx) hx
      (h2 _ hb _ hx) (refl _ _)
  exact ⟨fun ht b hb x hx => Test.trans (h _ hb _ hx) (ht.three b hb x hx),
    fun ht => ⟨hg,fun b hb x hx => Test.trans (rev (h _ hb _ hx)) (ht b hb x hx)⟩⟩

theorem guest_iff : Guest T p ↔ Bounded T p :=
  ⟨fun h => ⟨h.laws,fun i => (three_iff (h.laws.inputs i)).mp (h.src i),
    (three_iff h.laws.out).mp h.dst⟩,
   fun h => ⟨h.1,fun i => (three_iff (h.1.inputs i)).mpr (h.2.1 i),
    (three_iff h.1.out).mpr h.2.2⟩⟩

theorem host_bounded (p : A) : Bounded (host F hr) p := by
  have h := host_laws F hr
  have ab {G : GroupName A lam} (ha : G.abelian ⊤) : G.abelian p :=
    ⟨local_laws ha.1 le_top,fun _ _ => ha.2 _ le_top⟩
  exact ⟨⟨fun i => ab (h.inputs i),ab h.out,fun _ _ => h.mem _ le_top,
      fun _ _ => h.congr _ le_top,fun _ _ => h.additive _ le_top⟩,
    fun _ _ _ => (three_iff (input A).ab).mp (input A) _ le_top,
    fun _ _ => (three_iff (output hr).ab).mp (output hr) _ le_top⟩

theorem bounded_embeddings (h : Bounded T p) : T.embeds (host F hr) p :=
  universal F hr (guest_iff.mpr h)

def boundedProblem (A : Type) [CompleteBooleanAlgebra A] : Problem A where
  Guest := TensorName A (Fin 2) lam
  Host := TensorName A (Fin 2) lam
  guest p T := Bounded T p
  host p H := Bounded H p ∧ ∃ r, Chart.Presentation r H
  fits p T H := T.embeds H p

include F hr in
theorem one_cover (p : A) : (boundedProblem A).Cover (1 : Cardinal).ord p := by
  obtain ⟨i⟩ : Nonempty (1 : Cardinal.{0}).ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne one_ne_zero)
  exact ⟨fun _ => host F hr,fun _ => ⟨host_bounded F hr p,r,Chart.presentation hr F⟩,
    fun q hn _ _ h => ⟨q,hn,le_rfl,i,bounded_embeddings F hr h⟩⟩

include F hr in
theorem one_exact : (boundedProblem A).Exact 1 := by
  refine Problem.ofBounds (one_cover F hr) ?_
  intro τ hτ b hb h
  obtain ⟨_,_,hc⟩ := h
  obtain ⟨_,_,_,i,_⟩ := hc b hb le_rfl (host F hr) (host_bounded F hr b)
  have ht : τ = 0 := by simpa using hτ
  subst τ
  exact isEmptyElim i

end IU.Model1636.Hosts.Ternary
