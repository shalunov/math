import B2JumpBound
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

def injectionCell (V : ZFCModel.{0}) (X f : V.obj) :=
  ∀ i, V.mem i X → ∀ k, V.mem k X → ∀ y, V.mem y X →
    graphIn V X f i y → graphIn V X f k y → i = k

theorem injectionCell.form (V : ZFCModel.{0}) :
    Adm V (fun X s => injectionCell V X (s 0)) := by
  have a := graphIn_adm V 0 1 3 (by decide) (by decide) (by decide)
  have b := graphIn_adm V 0 2 3 (by decide) (by decide) (by decide)
  refine ((((a.imp (b.imp (Emb.equal V 1 2))).all 3).all 2).all 1).congr ?_
  intro X s
  simp (disch := decide) only [injectionCell,Function.update_self,Function.update_of_ne]

theorem injectionCell.image (e : Elementary V X Y j) (tx : V.isTrans X)
    (ty : V.isTrans Y) (u : V.mem A X) (v : V.mem B X) (r : V.mem f X)
    (h : V.Map f A B) (m : V.InjOn f A) : V.AtMost (V.app j A) (V.app j B) := by
  have start : injectionCell V X f := by
    intro i p k q y z a b
    have w := (graphIn_iff tx r p z).mp a
    have t := (graphIn_iff tx r q z).mp b
    exact m _ _ (pair_domain h w).1 (pair_domain h t).1 ((map_at h w).trans (map_at h t).symm)
  have g : injectionCell V Y (V.app j f) :=
    (e.transfer3 (injectionCell.form V) r u v).mp start
  have d := elementary_literal_map_image e tx ty u v r h
  refine ⟨_,d,?_⟩
  intro i k p q eq
  have y := ty _ (e.1.2 _ v).1 _ (d.2 _ q).1
  have z := (e.1.2 _ r).1
  have a := ty _ (e.1.2 _ u).1 _ p
  have b := ty _ (e.1.2 _ u).1 _ q
  have w := (d.2 _ p).2
  rw [eq] at w
  exact g _ a _ b _ y ((graphIn_iff ty z a y).mpr w) ((graphIn_iff ty z b y).mpr (d.2 _ q).2)

theorem issuedEdge.jumpLarge (a : issuedEdge V A T f) (h : Inaccessible V a.κ) :
    V.AtMost (V.power (V.power a.ℓ)) (V.app a.j a.κ) := by
  have u := a.issuer
  obtain ⟨W,v⟩ := u.v.restrict u.h.1.1 u.kδ
  obtain ⟨g,m,i,s⟩ := inaccessible_rank_enumeration h v
  obtain ⟨r,q,p,_⟩ := V.inverse m i s
  have z := column_level u.v u.kδ
  rw [u.v.agree v u.h.1.1 (below_top u.kδ) (at_top _ _)] at z
  have k := u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ
  have b := issuer_below u
  exact V.trans (sub_bound (a.lowFamilies h v)) (injectionCell.image u.el
    (u.r.trans u.θo (at_top _ _)) u.ty (b _ z) (b _ k) (b _ (rank_map_mem u.h u.v z k q)) q p)


end IU13B2.Dyadic.InternalTree.Loom
