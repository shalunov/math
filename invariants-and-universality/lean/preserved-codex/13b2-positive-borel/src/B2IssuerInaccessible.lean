import B2IssuerRegular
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

theorem issuedEdge.noInjection (a : issuedEdge V A T f)
    (d₀ : V.mem D (V.app a.W a.δ)) (same : V.app a.j D = D)
    (fix : ∀ x, V.mem x D → V.app a.j x = x) :
    ¬ V.AtMost a.κ D := by
  rintro ⟨g,m,i⟩
  obtain ⟨R,r⟩ := V.relate D a.κ (V.env g)
    (fun s => ∀ x, V.atPair (s 2) x (s 0) → x = s 1) (by sets16410)
  change V.Rel D a.κ R (fun x y => ∀ b, V.atPair g b x → b = y) at r
  obtain ⟨w,p,h⟩ := select r (by
    intro x _
    by_cases e : ∃ z, V.atPair g z x
    · obtain ⟨z,hit⟩ := e
      have l := (pair_domain m hit).1
      exact ⟨z,l,fun b s => i _ _ (pair_domain m s).1 l ((map_at m s).trans (map_at m hit).symm)⟩
    exact ⟨_,a.issuer.ωκ,fun b s => (e ⟨b,s⟩).elim⟩)
  exact a.noCofinal d₀ same fix ⟨w,p,fun x b =>
    ⟨_,(m.2 _ b).1,.inl (h _ (m.2 _ b).1 _ (m.2 _ b).2)⟩⟩

theorem issuedEdge.inaccessible (a : issuedEdge V A T f) : Inaccessible V a.κ := by
  have u := a.issuer
  have o := ord_mem u.h.1.1 u.kδ
  have k := u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ
  have low := u.v.trans u.h.1.1 (at_top _ _) _ k
  have card : V.Card a.κ := by
    refine ⟨o,?_⟩
    rintro x m ⟨g,p,_,onto⟩
    apply a.noCofinal (low _ m) (u.fixed _ m) (fun _ q => u.fixed _ (o.1 _ m _ q))
    refine ⟨g,p,?_⟩
    intro y hy
    obtain ⟨i,r,h⟩ := onto _ hy
    exact ⟨i,r,.inl h.symm⟩
  refine ⟨card,u.ωκ,⟨card,?_,fun _ m =>
    a.noCofinal (low _ m) (u.fixed _ m) (fun _ q => u.fixed _ (o.1 _ m _ q))⟩,?_⟩
  · obtain ⟨R,r⟩ := V.relate a.κ a.κ (V.env a.κ) (fun s => s 0 = s 1) (by sets16410)
    change V.Rel a.κ a.κ R (fun x y => x = y) at r
    obtain ⟨g,m,h⟩ := select r (fun x t => ⟨x,t,rfl⟩)
    exact ⟨g,m,fun x t => ⟨x,t,.inl (h _ t)⟩⟩
  intro x m
  have px := rank_power_mem u.h u.v (low _ m)
  have tr := u.r.trans u.θo (at_top _ _)
  have b := issuer_below u
  have fix := fun y (r : V.mem y (V.power x)) => rankSubsetCell.fixed u.el tr u.ty
    (b _ (low _ m)) (b _ px) (fun _ s => u.fixed _ (o.1 _ m _ s)) (u.fixed _ m) r
  have eq : V.app a.j (V.power x) = V.power x := by
    apply V.laws.ext
    intro y
    constructor
    · intro r
      have zy := u.ty _ (u.el.1.2 _ (b _ px)).1 _ r
      have s := (rankSubsetCell.image u.el tr u.ty (b _ (low _ m)) (b _ px) zy).mp r
      rw [u.fixed _ m] at s
      exact (V.laws.power_spec _ _).mpr s
    intro r
    have yx := tr _ (b _ px) _ r
    have g := (u.el.mem_iff yx (b _ px)).mpr r
    rwa [fix _ r] at g
  obtain ⟨α,_,l,t⟩ := below_cardinal card (a.noInjection px eq fix)
  exact ⟨α,l,t⟩


end IU13B2.Dyadic.InternalTree.Loom
