import B2BitFiber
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

/-- Internal tuples, including those of nonstandard finite length. -/
theorem seedCardinality (v : levels V ℓ W) (h : Inaccessible V ℓ)
    (tuples : ∀ s, V.mem s I → ∃ n, V.mem n V.omega ∧ V.Map s n ℓ) :
    V.AtMost I ℓ := by
  obtain ⟨f,m,i,s⟩ := inaccessible_rank_enumeration h v
  obtain ⟨g,q,inj,_⟩ := V.inverse m i s
  refine V.trans (sub_bound ?_) (show V.AtMost (V.app W ℓ) ℓ from ⟨g,q,inj⟩)
  intro a e
  obtain ⟨n,b,t⟩ := tuples _ e
  have low := v.ordinals h.1.1 (at_top _ _)
  have na := low _ (h.1.1.1 _ h.2.1 _ b)
  have r : V.Map a n (V.app W ℓ) :=
    ⟨t.1,fun _ p => ⟨low _ (t.2 _ p).1,(t.2 _ p).2⟩⟩
  obtain ⟨J,w,d⟩ := rank_image_closed h v na r
  exact rank_map_mem h v na w (f := a)
    ⟨t.1,fun _ p => ⟨(d _).mpr ⟨_,p,(t.2 _ p).2⟩,(t.2 _ p).2⟩⟩

theorem oneSeedStock (v : levels V δ W) (h : Inaccessible V δ)
    (k : V.mem ℓ δ) :
    ∃ D, codes V (V.succ V.empty) ℓ D ∧ V.AtMost ℓ D ∧
      ∀ t, V.mem t D → t ≠ V.empty ∧ DistinctFiniteSeed V ℓ t := by
  have a := V.laws.infinity.1.1
  have u := V.laws.infinity.1.2 _ a
  have z := at_top V V.empty
  have low := v.ordinals h.1.1 (at_top _ _)
  obtain ⟨P,p⟩ := V.cartesian (V.succ V.empty) ℓ
  obtain ⟨D,_,_,d⟩ := actual_bounded_extender_function_stock v h p
    (column_product h v (low _ (h.1.1.1 _ h.2.1 _ u)) (low _ k) p)
  refine ⟨D,d,?_,?_⟩
  · obtain ⟨R,r⟩ := V.relate ℓ D (V.env V.empty) (fun y => V.atPair (y 1) (y 2) (y 0))
      (by sets16410)
    change V.Rel ℓ D R (fun x y => V.atPair y V.empty x) at r
    apply disjoint_codes r
    · intro x m
      obtain ⟨f,b⟩ := intrinsic_seed_constant_map (D := V.succ V.empty) m
      exact ⟨f,(d _).mpr b.1.map,b.2 _ z⟩
    intro x y w _ _ hw t q
    exact (map_at ((d _).mp hw) t).symm.trans (map_at ((d _).mp hw) q)
  intro t m
  have th := (d _).mp m
  have uniq (i) (p : V.mem i (V.succ V.empty)) : i = V.empty :=
    ((V.mem_succ _ _).mp p).resolve_left (V.laws.empty_spec _)
  refine ⟨fun e => V.laws.empty_spec _ (e ▸ (th.2 _ z).2),⟨_,u,?_,?_⟩,?_⟩
  · intro x r
    obtain ⟨i,b,rfl⟩ := th.1 _ r
    exact ⟨_,_,b,(th.2 _ b).1,rfl⟩
  · intro i b
    exact ⟨_,(th.2 _ b).1,(th.2 _ b).2,fun _ r => (map_at th r).symm⟩
  intro i j x b c
  exact (uniq _ (pair_domain th b).1).trans (uniq _ (pair_domain th c).1).symm


end IU13B2.Dyadic.InternalTree.Loom
