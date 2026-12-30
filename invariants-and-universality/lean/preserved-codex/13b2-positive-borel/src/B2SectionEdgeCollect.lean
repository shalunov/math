import B2SectionEdgeAll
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


theorem fixedFrame.collectRoot (r : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H)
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
  obtain ⟨β,l,a₀'⟩ := rank_map_bounded h v ⟨_,h.2.1,sm⟩ m
  refine ⟨β,l,?_⟩
  intro n z nw u₀ zm
  have i := (d _).mpr ⟨(product_entry p _ _).mpr ⟨nw,u₀⟩,_,_,_,rfl,(r.levels.2 _ nw).2,zm⟩
  obtain ⟨k,n',z',g,A,B,eq,ar,a,b,q⟩ := y _ i
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  rw [← map_at v.1.choose_spec a] at b
  have e := r.diagram.admissible _ _ _ V.laws.infinity.1.1 nw (r.root _ nw) ar
  rw [← map_at e.1 b] at q
  exact ⟨_,_,ar,ordinal_in_actual_rank h.1.1 v (below_top l) (ord_mem h.1.1 k) (a₀' _ i),q⟩

end IU13B2.Dyadic.InternalTree.Loom
