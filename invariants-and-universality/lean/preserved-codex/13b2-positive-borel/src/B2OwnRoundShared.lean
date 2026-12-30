import B2OwnRoundEmpty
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

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}



theorem rowLevels.lowerMember (h : rowLevels V T (V.succ η) Y H)
    (e : V.atPair H η A) (t : V.isTrans T) (m : V.mem Y T)
    (l : V.mem i η) (u : V.atPair H i B) : V.mem B A := by
  have b := (pair_domain h.1 u).2
  exact (h.2 _ (at_top _ _) _ (pair_domain h.1 e).2 e _ (t _ m _ b)).mpr
    ⟨i,l,_,b,u,fun _ z => z⟩

theorem rowLevels.withinTop (h : rowLevels V T (V.succ η) Y H)
    (e : V.atPair H η A) (t : V.isTrans T) (m : V.mem Y T) (tr : V.isTrans A)
    (l : V.mem i (V.succ η)) (u : V.atPair H i B) : V.sub B A := by
  rcases (V.mem_succ _ _).mp l with a|rfl
  · exact tr _ (h.lowerMember e t m a u)
  rw [←map_at h.1 e,←map_at h.1 u]
  exact fun _ z => z

theorem rowLevels.commonSub (h : rowLevels V T (V.succ η) Y H)
    (h' : rowLevels V X (V.succ η) Y' H') (tr : V.isTrans A)
    (a : V.isTrans T) (b : V.isTrans X) (tz : V.mem Y T) (ax : V.mem A X)
    (r : V.atPair H η A) (o : V.Ordinal η) :
    ∀ i, V.mem i (V.succ η) → V.sub (V.app H i) (V.app H' i) := by
  obtain ⟨F,z⟩ := V.cut (V.succ η) (push H (V.env H'))
    (fun s => ∃ x y, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) y ∧ ¬ V.sub x y)
    (by sets16410)
  change ∀ i, V.mem i F ↔ V.mem i (V.succ η) ∧
    ∃ x y, V.atPair H i x ∧ V.atPair H' i y ∧ ¬ V.sub x y at z
  intro i im
  by_contra bad
  obtain ⟨k,kf,least⟩ := V.laws.foundation F (nonempty_set ((z _).mpr
    ⟨im,_,_,(h.1.2 _ im).2,(h'.1.2 _ im).2,bad⟩))
  obtain ⟨km,x,y,hx,hy,no⟩ := (z _).mp kf
  apply no
  intro l lx
  have lt := a _ (a _ tz _ (pair_domain h.1 hx).2) _ lx
  have la := h.withinTop r a tz tr km hx _ lx
  obtain ⟨j,jk,m,_,hm,sm⟩ := (h.2 _ km _ (pair_domain h.1 hx).2 hx _ lt).mp lx
  have jm := (ordinal_succ_native o).1 _ km _ jk
  have dst := h'.1.2 _ jm
  refine (h'.2 _ km _ (pair_domain h'.1 hy).2 hy _ (b _ ax _ la)).mpr
    ⟨j,jk,_,dst.1,dst.2,?_⟩
  intro q ql
  by_contra no'
  exact least _ jk ((z _).mpr ⟨jm,_,_,hm,dst.2,fun d => no' (d _ (sm _ ql))⟩)

end IU13B2.Dyadic.InternalTree.Loom
