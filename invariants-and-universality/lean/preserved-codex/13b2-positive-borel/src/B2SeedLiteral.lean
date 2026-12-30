import B2SeedRange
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

/-- A principal support label really is its own preimage. Neither the
    length nor the coordinates need be standard natural numbers. -/
theorem seed_literal (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem f X) (w : V.sub n ℓ) (p : V.Map (V.app j f) n ℓ)
    (fixed : ∀ i, V.mem i ℓ → V.mem i X ∧ V.app j i = i) : f = V.app j f := by
  have fwd (x i y : V.obj) (m : V.mem x X) (v : V.mem i n) (u : V.mem y ℓ)
      (eq : V.app j x = V.ordered i y) : x = V.ordered i y := by
    obtain ⟨g,h⟩ := fixed i (w _ v)
    obtain ⟨k,r⟩ := fixed y u
    apply (ordered_in_iff tx m g k).mp
    apply (e.transfer3 (ordered_test V 0 1 2 (by decide) (by decide) (by decide)) m g k).mpr
    apply (ordered_in_iff ty (e.1.2 _ m).1 (e.1.2 _ g).1 (e.1.2 _ k).1).mpr
    rwa [h,r]
  apply V.laws.ext
  intro x
  constructor
  · intro q
    have b := tx _ a _ q
    have z := (e.mem_iff b a).mpr q
    obtain ⟨i,v,r⟩ := p.1 _ z
    rw [fwd _ _ _ b v (p.2 _ v).1 r]
    exact (p.2 _ v).2
  intro q
  obtain ⟨i,v,rfl⟩ := p.1 _ q
  obtain ⟨g,h⟩ := fixed i (w _ v)
  obtain ⟨k,r⟩ := fixed _ (p.2 _ v).1
  apply (graphAt_iff e tx ty a g k).mp
  rw [h,r]
  exact (p.2 _ v).2

theorem issuedEdge.literalSpan (a : issuedEdge V A T f)
    (ta : V.isTrans A) (tt : V.isTrans T) (m : V.Map f A T) (y : seedClosed V a.κ A) :
    V.sub a.ℓ T ∧ V.sub a.I T ∧ NominalSpan V A T f a.I ∧
    ∀ s, V.mem s a.I → ∃ n, V.mem n V.omega ∧ V.Map s n a.ℓ := by
  obtain ⟨G',k,e,eq,onto,span⟩ := a.basis ta tt m y
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen a.issuer ta tt m a.edge
  have c₀ := o.seeds.coordinates
  have h := a.issuer
  have ty := h.el.map_trans h.ty (issuer_below h _ h.ax) ta
  have l := ord_mem h.h.1.1 h.ellδ
  have fix := fixed_on_covered tt e l.1 (seed_range e tt ty c₀ (by
    intro s hs
    obtain ⟨t,u,v⟩ := onto _ hs
    exact ⟨t,((eq _).mp u).1,v⟩))
  have w := l.1 _ h.kell _ h.ωκ
  have same (s) (x : V.mem s G') : s = V.app k s := by
    obtain ⟨z,u⟩ := (eq _).mp x
    exact seed_literal e tt ty z (fun _ b => l.1 _ w _ (V.omega_ord.1 _ (c₀.lengths.2 _ u).1 _ b))
      (c₀.labels _ u) fix
  have ie : G' = a.I := by
    apply V.laws.ext
    intro s
    constructor
    · intro x
      exact (same _ x).symm ▸ ((eq _).mp x).2
    intro x
    obtain ⟨t,u,v⟩ := onto _ x
    exact (same _ u).trans v ▸ u
  subst G'
  exact ⟨fun _ x => (fix _ x).1,fun _ x => ((eq _).mp x).1,span,
    fun _ x => ⟨_,(c₀.lengths.2 _ x).1,c₀.labels _ x⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
