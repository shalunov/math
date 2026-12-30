import B2ChartEvaluation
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


theorem chartUniqueValue (e : Elementary V X Y τ) (tx : V.isTrans X) (ty : V.isTrans Y)
    (b : V.mem B X) (s : V.mem x X) (y₀ : V.mem y X)
    (u : ∀ z, V.atPair B x z → z = y) :
    ∀ z, V.atPair (V.app τ B) (V.app τ x) z → z = V.app τ y := by
  have p : Adm V (fun Z v => ∀ z, V.mem z Z → graphIn V Z (v 0) (v 1) z → z = v 2) :=
    ((graphIn_adm V 0 1 3 (by decide) (by decide) (by decide)).imp
      (Emb.equal V 3 2)).all 3
  have d := (e.transfer3 p b s y₀).mp (by
    intro z m t
    exact u _ ((graphIn_iff tx b s m).mp t))
  intro z m
  have v := (e.1.2 _ b).1
  have k := (sharp_ambient_ordered_mem_fields ty (ty _ v _ m)).2
  exact d _ k ((graphIn_iff ty v (e.1.2 _ s).1 k).mpr m)

theorem chartComputation.of_square {X' : V.obj} (p : V.Map π X X') (q : V.Map σ Z Z')
    (u : V.Map i X Y) (v : V.Map j X' Y')
    (a : V.isTrans Y) (b : V.isTrans Y') (e : Elementary V Y Y' τ)
    (span : NominalSpan V X Y i D) (sub : V.sub D Z)
    (lab : ∀ s, V.mem s D → V.app τ s = V.app σ s)
    (sq : ∀ x, V.mem x X → V.app τ (V.app i x) = V.app j (V.app π x)) :
    chartComputation V D i j π σ τ := by
  intro x y
  constructor
  · intro m
    have xy := (pair_domain e.1 m).1
    rw [← map_at e.1 m]
    rcases span _ xy with ⟨g,z,rfl⟩|⟨g,s,z,w,s₁,r,t⟩
    · rw [sq _ z]
      exact ⟨_,_,(p.2 _ z).2,.inl ⟨(u.2 _ z).2,(v.2 _ (p.2 _ z).1).2⟩⟩
    have d := e.atPair a b (u.2 _ z).1 r
    have l := chartUniqueValue e a b (u.2 _ z).1 s₁ xy t
    rw [sq _ z,lab _ w] at d l
    exact ⟨_,_,(p.2 _ z).2,.inr ⟨_,_,_,_,(u.2 _ z).2,(v.2 _ (p.2 _ z).1).2,
      w,(q.2 _ (sub _ w)).2,r,d,l⟩⟩
  rintro ⟨g,g',z,t⟩
  have c := sq _ (pair_domain p z).1
  rw [map_at p z] at c
  rcases t with ⟨l,r⟩|⟨d,k,s,s',l,r,w,l₁,g₁,_,y₁⟩
  · rw [map_at u l,map_at v r] at c
    exact c ▸ (e.1.2 _ (pair_domain u l).2).2
  rw [map_at u l,map_at v r] at c
  have dx := (pair_domain u l).2
  have xx := (sharp_ambient_ordered_mem_fields a (a _ dx _ g₁)).2
  have t₁ := e.atPair a b dx g₁
  rw [c,lab _ w,map_at q l₁] at t₁
  exact (y₁ _ t₁) ▸ (e.1.2 _ xx).2


end IU13B2.Dyadic.InternalTree.Loom
