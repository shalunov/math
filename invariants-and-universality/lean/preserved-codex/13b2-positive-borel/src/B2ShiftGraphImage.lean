import B2ShiftTupleTest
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

/-- Transport a small elementary graph even when the target is only
    transitive. The lifted finite stocks and least truth predicates are
    those of the nominal old tuple/least theorems. -/
theorem shiftGraphImage (h : Inaccessible V δ) (v : levels V δ W)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (sub : V.sub (V.app W δ) X) (ax : V.mem A (V.app W δ)) (bx : V.mem B (V.app W δ))
    (a : ∃ x, V.mem x A) (p : Elementary V A B f) :
    Elementary V (V.app j A) (V.app j B) (V.app j f) := by
  have fx := sub _ (rank_map_mem h v ax bx p.1)
  have m := elementary_literal_map_image e tx ty (sub _ ax) (sub _ bx) fx p.1
  refine ⟨m,pullTest.injection e tx ty (sub _ ax) (sub _ bx) fx p m,?_⟩
  intro n nw U' W' a' b' D' E' least s t su tw mt
  have b : ∃ y, V.mem y B := ⟨_,(p.1.2 _ a.choose_spec).1⟩
  obtain ⟨U,cu⟩ := V.map_space n A
  obtain ⟨Z,cz⟩ := V.map_space n B
  let inc := reflexiveInclusion V
  have ca : codes V n (V.app j A) (V.app j U) :=
    actual_aligned_old_tuple inc h v e tx ty sub ax a nw cu
  have cb : codes V n (V.app j B) (V.app j Z) :=
    actual_aligned_old_tuple inc h v e tx ty sub bx b nw cz
  have ua := V.laws.ext U' (V.app j U) (fun z => (a' z).trans (ca z).symm)
  have ub := V.laws.ext W' (V.app j Z) (fun z => (b' z).trans (cb z).symm)
  subst U' W'
  have inside {C P : V.obj} (d : V.mem P (V.app W δ)) (co : codes V n P C) :
      V.mem C (V.app W δ) := by
    obtain ⟨Z₁,z₁⟩ := V.cartesian n P
    have k := v.trans h.1.1 (at_top _ _) _ (rank_omega_mem h v) _ nw
    exact rank_subset_mem v (rank_power_mem h v (column_product h v k d z₁))
      (fun _ u => (V.laws.power_spec _ _).mpr
        (fun _ z => (z₁ _).mpr ((LevyGraph.of_map ((co _).mp u)).1 _ z)))
  have ux := inside ax cu
  have zx := inside bx cz
  obtain ⟨D,l,r⟩ := least_closed_factors ca cu cb least
  obtain ⟨E,i,k⟩ := least_closed_factors cu cz cb r
  have flip : ∀ G, Closed V n A (V.app j A) U (V.app j U) G → V.atPair G D D' := by
    intro G cg
    obtain ⟨_,c,sw⟩ := actual_closed_relation_swap cg
    exact (sw _ _).mp (l _ c)
  obtain ⟨hd,rfl⟩ := actual_aligned_old_least inc h v e tx ty sub ax a nw cu ca flip
  obtain ⟨he,rfl⟩ := actual_aligned_old_least inc h v e tx ty sub bx b nw cz cb k
  have old : pullTest V X f U D Z E := by
    intro g gx gu q qx qz t₀
    have u := (bounded_seed_pull_iff tx gx fx qx).mp t₀
    exact p.2.2 n nw _ _ cu cz D E i g q gu qz
      (fun _ v₀ => seed_pull_function_read ((cu _).mp gu) p.1 ((cz _).mp qz) u v₀)
  have new := old.transport e fx (sub _ ux) (sub _ (rank_subset_mem v ux
    ((V.laws.power_spec _ _).mp hd))) (sub _ zx) (sub _ (rank_subset_mem v zx
    ((V.laws.power_spec _ _).mp he)))
  have sm := (ca _).mp su
  have tm := (cb _).mp tw
  obtain ⟨g,gm,pu⟩ := actual_seed_pull_function sm m
  have same := V.map_ext gm tm (fun x v₀ =>
    (seed_pull_function_read sm m gm pu v₀).trans (mt x v₀).symm)
  subst g
  have sy := ty _ (e.1.2 _ (sub _ ux)).1 _ su
  have t₁ := ty _ (e.1.2 _ (sub _ zx)).1 _ tw
  exact new _ sy su _ t₁ tw ((bounded_seed_pull_iff ty sy (e.1.2 _ fx).1 t₁).mpr pu)

end IU13B2.Dyadic.InternalTree.Loom
