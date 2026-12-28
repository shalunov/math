import IU13BSkipSplit

namespace IU13B1.Skipped
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}

variable {Γ Δ : Type} {ρ₀ : Γ → Nat → V.obj}
variable {U₀ V₀ W₀ : Γ → V.obj → Prop} {I₀ J₁ K₀ : Γ → V.obj}

def Row (V : ZFCModel.{0}) (π r i x : V.obj) :=
  ∀ n, V.mem n V.omega → (V.mem n x ↔ Bit V π r i n)

theorem overwrite (p : Grid V π) (hi : V.mem i V.omega) (r x : V.obj) :
    ∃ t, real V t ∧ Row V π t i x ∧
      ∀ j y, j ≠ i → Row V π r j y → Row V π t j y := by
  obtain ⟨t,d⟩ := V.cut V.omega (push π (push i (push r (V.env x))))
    (fun s => (∃ n, V.mem n (s 4) ∧ Address V (s 1) (s 2) n (s 0)) ∨
      (V.mem (s 0) (s 3) ∧ ¬∃ n, Address V (s 1) (s 2) n (s 0)))
    (by unfold Address; int16410)
  change ∀ k, V.mem k t ↔ V.mem k V.omega ∧ ((∃ n, V.mem n x ∧ Address V π i n k) ∨
    (V.mem k r ∧ ¬∃ n, Address V π i n k)) at d
  refine ⟨_,(V.laws.power_spec _ _).mpr (fun _ h => ((d _).mp h).1),?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,a⟩ := p.total hi hn
    rw [read_grid p a,d,and_iff_right hk]
    constructor
    · exact fun h => Or.inl ⟨_,h,a⟩
    rintro (⟨m,e,w⟩|⟨_,b⟩)
    · rwa [(p.unique a w).2]
    exact (b ⟨_,a⟩).elim
  intro j y h s n hn
  rw [s n hn]
  have dom {k} (e : Address V π j n k) : V.mem k V.omega := by
    obtain ⟨_,_,g,_⟩ := p
    exact (pair_domain g (address_iff.mp e)).2
  constructor
  · rintro ⟨k,a,b⟩
    exact ⟨k,(d k).mpr ⟨dom b,.inr ⟨a,fun ⟨_,u⟩ => h (p.unique b u).1⟩⟩,b⟩
  rintro ⟨k,a,b⟩
  rcases ((d k).mp a).2 with ⟨_,_,u⟩|⟨m,_⟩
  · exact (h (p.unique b u).1).elim
  exact ⟨_,m,b⟩

theorem four_rows (p : Grid V π) (x y z w : V.obj) :
    ∃ r, real V r ∧ Inputs V π x y z r ∧ Row V π r (V.succ V.two) w := by
  have h₀ := V.laws.infinity.1.1
  have h₁ : V.mem V.one V.omega := V.laws.infinity.1.2 _ h₀
  have h₂ : V.mem V.two V.omega := V.laws.infinity.1.2 _ h₁
  have h₃ := V.laws.infinity.1.2 _ h₂
  have d {i j : V.obj} (m : V.mem i j) : i ≠ j := by
    rintro rfl
    exact IU16410.not_self V _ m
  have d₁ : V.one ≠ V.two := d ((V.mem_succ _ _).mpr (.inr rfl))
  have d₂ : V.two ≠ V.succ V.two := d ((V.mem_succ _ _).mpr (.inr rfl))
  have d₃ : V.one ≠ V.succ V.two :=
    d ((V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inr rfl))))
  obtain ⟨b,_,b₁,_⟩ := overwrite p h₀ V.empty x
  obtain ⟨c,_,c₁,c₂⟩ := overwrite p h₁ b y
  obtain ⟨a,_,a₁,a₂⟩ := overwrite p h₂ c z
  obtain ⟨r,v,t₁,t₂⟩ := overwrite p h₃ a w
  have left := t₂ _ _ (V.succ_ne _).symm (a₂ _ _ (V.succ_ne _).symm
    (c₂ _ _ (V.succ_ne _).symm b₁))
  have mid := t₂ _ _ d₃ (a₂ _ _ d₁ c₁)
  have last := t₂ _ _ d₂ a₁
  exact ⟨r,v,fun n hn => ⟨left n hn,mid n hn,last n hn⟩,t₁⟩

theorem unpack_registers (V : ZFCModel.{0}) (π : V.obj) :
    ∃ F : V.obj → V.obj → V.obj, (∀ i, Register V (F i)) ∧
      ∀ i x r, real V x → real V r → Row V π r i x → F i r = x := by
  obtain ⟨t,g,h⟩ := initial_register V
  choose F w e using fun i => g.read π i
  refine ⟨F,w,?_⟩
  intro i x r hx hr l
  apply Wadge.real_ext ((w i).1 _) hx
  intro n m
  rw [e,h r hr,and_iff_right m]
  exact (l n m).symm

end IU13B1.Skipped
