import B2OwnClubRead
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


theorem prefixWord.pad_pair (q : prefixWord V κ V.empty x n z b)
    (r : prefixWord V κ V.empty x n Z d) (w : V.mem n V.omega)
    (m : V.Map z n κ) (p : V.Map Z n κ)
    (xb : V.mem x i) (yx : V.mem y X) (yi : V.mem y i) (s : V.sub κ X) :
    ∃ a c, V.Map a V.omega X ∧ V.Map c V.omega X ∧ V.atPair a V.empty y ∧ V.atPair c V.empty y ∧
      (∀ l j k, V.atPair b l j → V.atPair d l k →
        ∃ u, V.mem u V.omega ∧ V.atPair a u j ∧ V.atPair c u k) ∧
      tupleAssignment V i n z Z a c := by
  have u := V.laws.infinity.1.2 _ w
  have lift {b} (h : V.Map b (V.succ n) κ) : V.Map b (V.succ n) X :=
    ⟨h.1,fun _ e => ⟨s _ (h.2 _ e).1,(h.2 _ e).2⟩⟩
  obtain ⟨a,ma,e,t,l⟩ := wordPad yx u (lift q.map)
  obtain ⟨c,mc,e',t',l'⟩ := wordPad yx u (lift r.map)
  refine ⟨a,c,ma,mc,e,e',fun _ _ _ h g => ⟨_,V.laws.infinity.1.2 _
    (V.omega_ord.1 _ u _ (pair_domain q.map h).1),t _ _ h,t' _ _ g⟩,?_⟩
  intro j v
  rcases omega_split v with rfl|⟨j,h,rfl⟩
  · exact .inl ⟨(map_at ma e).trans (map_at mc e').symm,(map_at ma e).symm ▸ yi⟩
  by_cases a' : V.mem j (V.succ n)
  · obtain ⟨x',l⟩ := q.map.2 j a'
    rcases q.cases w m l with ⟨rfl,_⟩|⟨k,rfl,b'⟩
    · have a' := map_at ma (t _ _ q.2.1)
      exact .inl ⟨a'.trans (map_at mc (t' _ _ r.2.1)).symm,a'.symm ▸ xb⟩
    have k' := (pair_domain m b').1
    exact .inr ⟨k,k',map_at ma (t _ _ (q.2.2 _ _ (m.2 _ k').2 _ rfl)),
      map_at mc (t' _ _ (r.2.2 _ _ (p.2 _ k').2 _ rfl))⟩
  have outside {k} (kw : V.mem k (V.succ n)) (e : V.succ j = V.succ k) : False :=
    a' ((V.succ_inj h (V.omega_ord.1 _ u _ kw) e).symm ▸ kw)
  have aa := (l _ v).resolve_right (fun ⟨_,k,e,_⟩ => outside k e)
  have cc := (l' _ v).resolve_right (fun ⟨_,k,e,_⟩ => outside k e)
  exact .inl ⟨aa.trans cc.symm,aa.symm ▸ yi⟩

end IU13B2.Dyadic.InternalTree.Loom
