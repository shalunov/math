import B2PositiveBlock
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

structure boundedMarkBlock (V : ZFCModel.{0}) (κ B γ X J f : V.obj) : Prop where
  good : goodMarkedSet V κ (V.adjoin B γ) X J
  length : orderedBlock V V.omegaOne J f
  high : ∀ i, V.mem i J → V.mem γ i
  full : ∀ i, V.mem i J → V.sub (V.adjoin B γ) i
  recover : ∀ x, V.mem x B ↔ V.mem x (V.adjoin B γ) ∧ V.mem x γ
  endpoint : ∀ x, V.mem x (V.adjoin B γ) →
    ((∀ y, V.mem y (V.adjoin B γ) → ¬ V.mem x y) ↔ x = γ)

theorem omegaOneGood.bounded (l : omegaOneGood V κ) (a : Inaccessible V κ)
    (w : V.mem γ κ) (s : V.sub B γ) :
    ∃ X J f, boundedMarkBlock V κ B γ X J f := by
  have b : V.sub (V.adjoin B γ) κ := by
    intro x h
    rcases (V.adjoin_iff _ _ _).mp h with p|rfl
    · exact a.1.1.1 _ w _ (s _ p)
    exact w
  obtain ⟨X,I,p,g,m⟩ := l _ b
  obtain ⟨J,f,u,pos,t⟩ := m.positive
  have h := g.thin u
  have r : ∀ i, V.mem i J → V.mem γ i := fun i v => h.endpoint a w s v (pos _ v)
  refine ⟨X,J,f,h,t,r,?_,?_,?_⟩
  · intro i v x j
    rcases (V.adjoin_iff _ _ _).mp j with p|rfl
    · exact a.1.1.2.1 _ (h.ordinals _ v) _ (r _ v) _ (s _ p)
    exact r _ v
  · intro x
    rw [V.adjoin_iff]
    refine ⟨fun v => ⟨.inl v,s _ v⟩,?_⟩
    rintro ⟨p|rfl,q⟩
    · exact p
    exact (not_self q).elim
  intro x v
  constructor
  · intro j
    exact ((V.adjoin_iff _ _ _).mp v).resolve_left
      (fun z => j γ ((V.adjoin_iff _ _ _).mpr (.inr rfl)) (s _ z))
  rintro rfl y d q
  rcases (V.adjoin_iff _ _ _).mp d with c|rfl
  · exact not_self (a.1.1.2.1 _ w _ (s _ c) _ q)
  exact not_self q

theorem boundedMarkBlock.cut (p : boundedMarkBlock V κ B γ X J f) (v : V.mem i J) :
    ∃ Y, relativeLast V (sharpMarkedDefBase V (V.adjoin B γ)) i Y ∧ V.sub Y X ∧
      ∀ (s : SharpTruthFrame V Y (V.adjoin B γ)) (t : SharpTruthFrame V X (V.adjoin B γ)),
        markedFrame V s → markedFrame V t → ∀ c, V.mem c s.C → V.mem c t.C →
          ∀ g, V.Map g V.omega Y → (V.atPair s.S c g ↔ V.atPair t.S c g) := by
  obtain ⟨A,Y,q,b,c,d⟩ := p.good.cuts _ v
  have e := V.laws.ext A (V.adjoin B γ) (fun x => (q x).trans
    ⟨And.left,fun m => ⟨m,p.full i v x m⟩⟩)
  subst A
  exact ⟨Y,b,c,d⟩


end IU13B2.Dyadic.InternalTree.Loom
