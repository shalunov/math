import B2ShiftBeyond
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}


/-- A finite demand on a single hull, prior to taking its collapse. -/
def chartRequires (V : ZFCModel.{0}) (P : V.obj → Prop) :=
  ∃ l, ∀ A, Honest V l A → P A

theorem chartRequires.both {P Q : V.obj → Prop} (p : chartRequires V P)
    (q : chartRequires V Q) : chartRequires V (fun A => P A ∧ Q A) := by
  obtain ⟨l,h⟩ := p
  obtain ⟨r,k⟩ := q
  exact ⟨l ++ r,fun A z => ⟨h A (fun φ i => z φ (List.mem_append_left _ i)),
    k A (fun φ i => z φ (List.mem_append_right _ i))⟩⟩

theorem chartRequires.weaken {P Q : V.obj → Prop} (p : chartRequires V P)
    (r : ∀ A, P A → Q A) : chartRequires V Q := by
  obtain ⟨l,h⟩ := p
  exact ⟨l,fun A z => r A (h A z)⟩

theorem chartRequires.realize {P : V.obj → Prop} (p : chartRequires V P)
    (params : List V.obj) :
    ∃ X A T f, Fragment.Collapse V X A T f [] ∧ V.sub V.omega A ∧
      (∀ x ∈ params, V.mem x A) ∧ P A := by
  obtain ⟨l,h⟩ := p
  obtain ⟨X,A,T,f,c,m,t⟩ := internal_hull l (V.refl_bound V.omega) params
  exact ⟨X,A,T,f,c.c,m,t,h _ c.honest⟩

theorem chartWitness {P : (Nat → V.obj) → Prop} (h : V.D P) :
    chartRequires V (fun A => ∀ s : Nat → V.obj, (∀ i, V.mem (s i) A) →
      (∃ z, P (push z s)) → ∃ z, V.mem z A ∧ P (push z s)) := by
  obtain ⟨φ,r⟩ := h
  refine ⟨[φ, .all (.imp φ .bot)],?_⟩
  rintro A u s m ⟨z,t⟩
  by_contra h
  have n : Fragment.Sat V A s (.all (.imp φ .bot)) := by
    intro x a e
    exact h ⟨x,a,(r _).mp ((u φ (by simp) _ (by rintro (_|i); exact a; exact m i)).mp e)⟩
  exact ((u _ (by simp) s m).mp n) z ((r _).mpr t)

theorem chartTwo (P : V.obj → V.obj → V.obj → Prop)
    (h : V.D (fun s => P (s 0) (s 1) (s 2))) :
    chartRequires V (fun A => ∀ x y, V.mem x A → V.mem y A →
      (∃ z, P z x y) → ∃ z, V.mem z A ∧ P z x y) :=
  (chartWitness h).weaken (fun _ u x y m n =>
    u (push x (fun _ => y)) (by rintro (_|i); exact m; exact n))

theorem chartFour (P : V.obj → V.obj → V.obj → V.obj → V.obj → Prop)
    (h : V.D (fun s => P (s 0) (s 1) (s 2) (s 3) (s 4))) :
    chartRequires V (fun A => ∀ x y u v, V.mem x A → V.mem y A → V.mem u A → V.mem v A →
      (∃ z, P z x y u v) → ∃ z, V.mem z A ∧ P z x y u v) :=
  (chartWitness h).weaken (fun _ p x y u v m n a b =>
    p (push x (push y (push u (fun _ => v)))) (by
      rintro (_|_|_|i); exact m; exact n; exact a; exact b))


end IU13B2.Dyadic.InternalTree.Loom
