import B2ChartSmall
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


theorem chartSmall.pair (h : chartSmall V X) (a : V.mem x X) (b : V.mem y X) :
    V.mem (V.pair x y) X := by
  have z := V.laws.infinity.1.1
  have w := V.laws.infinity.1.2 _ z
  obtain ⟨D,d⟩ := V.relate (V.pair x y) V.omega
    (push x (push V.empty (V.env (V.succ V.empty))))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ (s 0 ≠ s 2 ∧ s 1 = s 4)) (by sets16410)
  change V.Rel (V.pair x y) V.omega D (fun t i =>
    t = x ∧ i = V.empty ∨ t ≠ x ∧ i = V.succ V.empty) at d
  obtain ⟨f,m,r⟩ := select d (by
    intro t _
    by_cases e : t = x
    · exact ⟨_,z,.inl ⟨e,rfl⟩⟩
    exact ⟨_,w,.inr ⟨e,rfl⟩⟩)
  refine h _ ⟨_,m,?_⟩ ?_
  · intro u v p q l
    have t := r _ p
    rw [l] at t
    rcases t with ⟨e,g⟩|⟨e,g⟩ <;> rcases r _ q with ⟨j,k⟩|⟨j,k⟩
    · exact e.trans j.symm
    · exact (V.succ_ne _ (k.symm.trans g)).elim
    · exact (V.succ_ne _ (g.symm.trans k)).elim
    exact (((V.laws.pair_spec _ _ _).mp p).resolve_left e).trans
      (((V.laws.pair_spec _ _ _).mp q).resolve_left j).symm
  intro i p
  rcases (V.laws.pair_spec _ _ _).mp p with rfl|rfl
  · exact a
  exact b

theorem chartSmall.ordered (h : chartSmall V X) (a : V.mem x X) (b : V.mem y X) :
    V.mem (V.ordered x y) X :=
  h.pair (h.pair a a) (h.pair a b)

theorem chartCount.subset (c : Count V X) (s : V.sub Y X) : Count V Y := by
  obtain ⟨j,m,t⟩ := c
  obtain ⟨k,h,r⟩ := chartRestrict m s (fun _ z => z)
  exact ⟨k,h,fun x y a b e =>
    t _ _ (s _ a) (s _ b) ((r _ a).symm.trans (e.trans (r _ b)))⟩

theorem chartSmall.graph (h : chartSmall V X) (c : Count V D) (s : V.sub D X)
    (a : ∀ t, V.mem t f → ∃ i y, V.mem i D ∧ V.mem y X ∧ t = V.ordered i y)
    (b : ∀ i x y, V.atPair f i x → V.atPair f i y → x = y) :
    V.mem f X := by
  obtain ⟨l,m,t⟩ := c
  obtain ⟨E,r⟩ := V.relate f V.omega (V.env l)
    (fun s => ∃ i y, s 0 = V.ordered i y ∧ V.atPair (s 2) i (s 1)) (by sets16410)
  change V.Rel f V.omega E (fun x k => ∃ i y, x = V.ordered i y ∧ V.atPair l i k) at r
  obtain ⟨g,u,v⟩ := select r (by
    intro x z
    obtain ⟨i,y,d,_,rfl⟩ := a x z
    exact ⟨_,(m.2 _ d).1,i,y,rfl,(m.2 _ d).2⟩)
  refine h _ ⟨g,u,?_⟩ ?_
  · intro x y r₁ r₂ e
    obtain ⟨i,p,rfl,l₁⟩ := v _ r₁
    obtain ⟨k,q,rfl,l₂⟩ := v _ r₂
    have eq := t _ _ (pair_domain m l₁).1 (pair_domain m l₂).1
      ((map_at m l₁).trans (e.trans (map_at m l₂).symm))
    subst k
    exact congrArg _ (b _ _ _ r₁ r₂)
  intro p q
  obtain ⟨i,y,d,w,rfl⟩ := a _ q
  exact h.ordered (s _ d) w


end IU13B2.Dyadic.InternalTree.Loom
