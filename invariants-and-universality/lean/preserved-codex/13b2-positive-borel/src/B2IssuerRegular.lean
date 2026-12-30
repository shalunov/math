import B2NoEqualSupport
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

def upperRangeCell (V : ZFCModel.{0}) (X D κ g : V.obj) :=
  ∀ x, V.mem x X → V.mem x κ →
    ∃ i, V.mem i X ∧ V.mem i D ∧ ∃ y, V.mem y X ∧ graphIn V X g i y ∧
      (x = y ∨ V.mem x y)

theorem upperRangeCell.form (V : ZFCModel.{0}) :
    Adm V (fun X s => upperRangeCell V X (s 0) (s 1) (s 2)) := by
  have g := graphIn_adm V 2 4 5 (by decide) (by decide) (by decide)
  have w := (g.and ((Emb.equal V 3 5).or (Emb.member V 3 5))).some 5
  refine (((Emb.member V 3 1).imp (((Emb.member V 4 0).and w).some 4)).all 3).congr ?_
  intro X s
  simp (disch := decide) only [upperRangeCell,Function.update_self,Function.update_of_ne]

theorem issuedEdge.noCofinal (a : issuedEdge V A T f)
    (d₀ : V.mem D (V.app a.W a.δ)) (same : V.app a.j D = D)
    (fix : ∀ x, V.mem x D → V.app a.j x = x) :
    ¬ ∃ g, V.Map g D a.κ ∧ ∀ x, V.mem x a.κ →
      ∃ i, V.mem i D ∧ (x = V.app g i ∨ V.mem x (V.app g i)) := by
  rintro ⟨g,m,q⟩
  have u := a.issuer
  have t := u.r.trans u.θo (at_top _ _)
  have b := issuer_below u
  have k₀ := u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ
  have k := b _ k₀
  have d := b _ d₀
  have p := b _ (rank_map_mem u.h u.v d₀ k₀ m)
  have init : upperRangeCell V (V.app a.R a.θ) D a.κ g := by
    intro x _ w
    obtain ⟨i,r,v⟩ := q _ w
    have ix := t _ d _ r
    have yx := t _ k _ (m.2 _ r).1
    exact ⟨i,ix,r,_,yx,(graphIn_iff t p ix yx).mpr (m.2 _ r).2,v⟩
  have hit : upperRangeCell V a.Y (V.app a.j D) (V.app a.j a.κ) (V.app a.j g) :=
    (u.el.transfer3 (upperRangeCell.form V) d k p).mp init
  rw [same] at hit
  obtain ⟨i,v,r,y,z,gr,hi⟩ := hit _ (u.ty _ (u.el.1.2 _ k).1 _ a.moves) a.moves
  have w := (graphIn_iff u.ty (u.el.1.2 _ p).1 v z).mp gr
  have i₀ := t _ d _ r
  have y₀ := (m.2 _ r).1
  have move := elementary_atPair_image u.el t u.ty p i₀ (t _ k _ y₀) (m.2 _ r).2
  rw [fix _ r,u.fixed _ y₀] at move
  have map := elementary_literal_map_image u.el t u.ty d k p m
  have eq := (map_at map w).symm.trans (map_at map move)
  rw [eq] at hi
  exact hi.elim (fun h => not_self (h ▸ y₀ : V.mem (V.app g i) (V.app g i)))
    (fun h => not_self ((ord_mem u.h.1.1 u.kδ).1 _ y₀ _ h))


end IU13B2.Dyadic.InternalTree.Loom
