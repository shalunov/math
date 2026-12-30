import B2TallCount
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


theorem fixedFrame.collectRootAtCard (r : fixedFrame V L I J U F)
    (h : uncountableHeight V κ) (s₀ : boundedOmega V κ) (v : IU13B1.Large.levels V κ H)
    (c : ∀ n, V.mem n V.omega → rootCover V L J H κ n)
    (cnt : Count V G₁) :
    ∃ β, V.mem β κ ∧ ∀ n z, V.mem n V.omega → V.mem z G₁ → V.mem z (V.app L n) →
      ∃ g b, StageArrow V J V.empty n g ∧ V.mem b β ∧ V.mem z (V.app g (V.app H b)) := by
  obtain ⟨O,p⟩ := V.cartesian V.omega G₁
  obtain ⟨D,d⟩ := V.cut O (V.env L)
    (fun s => ∃ n z Y, s 0 = V.ordered n z ∧ V.atPair (s 1) n Y ∧ V.mem z Y) (by sets16410)
  change ∀ x, V.mem x D ↔ V.mem x O ∧ ∃ n z Y, x = V.ordered n z ∧ V.atPair L n Y ∧ V.mem z Y at d
  obtain ⟨R,u⟩ := V.relate D (V.app H κ) (push J (push H (push κ (V.env V.empty))))
    (fun s => V.mem (s 1) (s 4) ∧ ∃ n z g A B,
      s 0 = V.ordered n z ∧ StageArrow V (s 2) (s 5) n g ∧
      V.atPair (s 3) (s 1) A ∧ V.atPair g A B ∧ V.mem z B) (by unfold StageArrow; sets16410)
  change V.Rel D (V.app H κ) R (fun x b => V.mem b κ ∧ ∃ n z g A B,
    x = V.ordered n z ∧ StageArrow V J V.empty n g ∧ V.atPair H b A ∧
    V.atPair g A B ∧ V.mem z B) at u
  obtain ⟨f,m,y⟩ := select u (by
    intro a t
    obtain ⟨l,n,z,Y,rfl,q,s'⟩ := (d _).mp t
    obtain ⟨g,b,A,B,w,k,a₀',b₀,y₀⟩ := c _ ((product_entry p _ _).mp l).1 _ q z s'
    exact ⟨_,v.ordinals h.1.1 (at_top _ _) _ k,k,_,_,_,_,_,rfl,w,a₀',b₀,y₀⟩)
  have sm := chartCount.subset (StemCode.count_product p (V.refl_bound _) cnt)
    (show V.sub D O from fun _ l => ((d _).mp l).1)
  obtain ⟨β,l,a₀'⟩ := s₀.values h.2 sm
    (show V.Map f D κ from ⟨m.1,fun _ b => ⟨(y _ b).1,(m.2 _ b).2⟩⟩)
  refine ⟨β,l,?_⟩
  intro n z nw u₀ zm
  have i := (d _).mpr ⟨(product_entry p _ _).mpr ⟨nw,u₀⟩,_,_,_,rfl,(r.levels.2 _ nw).2,zm⟩
  obtain ⟨k,n',z',g,A,B,eq,ar,a,b,q⟩ := y _ i
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  rw [← map_at v.1.choose_spec a] at b
  have e := r.diagram.admissible _ _ _ V.laws.infinity.1.1 nw (r.root _ nw) ar
  rw [← map_at e.1 b] at q
  exact ⟨_,_,ar,a₀' _ i,q⟩

theorem fixedFrame.uniformRootAtCard (r : fixedFrame V L I J U F)
    (h : uncountableHeight V κ) (s₀ : boundedOmega V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (m : V.mem η κ) (cnt : Count V G₁)
    (span : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ K, NominalSpan V (V.app L k) (V.app L (V.succ m)) j K) :
    ∃ β, V.mem β κ ∧ V.mem η β ∧
      ∀ n z, V.mem n V.omega → V.mem z G₁ → V.mem z (V.app L n) → rootBound V L J β n z := by
  obtain ⟨τ,l,b₀⟩ := r.collectRootAtCard h s₀ v (r.coverAllAtCard h v x span) cnt
  obtain ⟨β,p,q,t⟩ : ∃ β, V.mem β κ ∧ V.mem η β ∧ V.sub τ β := by
    rcases V.ord_compare (ord_mem h.1.1 m) (ord_mem h.1.1 l) with g|g
    · exact ⟨_,(h.row v).next _ m,at_top _ _,fun _ a => below_top (g _ a)⟩
    exact ⟨_,l,g,fun _ a => a⟩
  refine ⟨_,p,q,?_⟩
  intro n z nw zg zm
  obtain ⟨g,b,a,k,c⟩ := b₀ _ _ nw zg zm
  have w := V.laws.infinity.1.1
  have e := r.diagram.admissible _ _ _ w nw (r.root _ nw) a
  rw [x] at e
  have t₁ := v.trans h.1.1 (at_top _ _)
  have t₂ := r.diagram.ranks _ nw
  have s' := (e.sub_iff t₁ t₂ (column_level v (h.1.1.1 _ p _ (t _ k))) (column_level v p)).mpr
    (v.mono h.1.1 (below_top p) (t _ k))
  exact ⟨_,_,a,(e.1.2 _ (column_level v p)).1,
    (stageLevel.image e t₁ t₂ (v.ordinals h.1.1 (at_top _ _) _ p)
      (column_level v p)).mp ((h.row v).level p),s' _ c⟩

end IU13B2.Dyadic.InternalTree.Loom
