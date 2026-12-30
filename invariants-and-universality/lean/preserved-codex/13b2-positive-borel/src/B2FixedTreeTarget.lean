import B2FixedTreeLists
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

theorem chartEnum.liftFixed (l : chartEnum V L T E)
    (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (q : chartBase V Q) (tq : V.isTrans Q) (qx : V.mem Q X)
    (tr : V.isTrans T) (ct : Count V T) (m : V.Map ρ V.omega T) (o : V.Onto ρ V.omega T) :
    V.sub T X ∧ (∀ i, V.mem i T → V.app j i = i) ∧ V.mem E X ∧ V.app j E = E := by
  have sub := a _ qx
  obtain ⟨s,t⟩ := q.small.contains tr ct
  have wx := sub _ q.omega
  have rx := sub _ (q.small.map (V.refl_bound _) (tq _ q.omega) m s)
  have z := (chartCountableFixed e a b wx (sub _ t) rx m o tr).2
  have g := l.1.choose_spec
  have f i (iw : V.mem i V.omega) : V.mem (V.app E i) X :=
    sub _ (q.small.map (V.refl_bound _) (tq _ q.omega) (l.2 _ iw).2.1
      (fun _ p => s _ ((l.2 _ iw).1 _ p)))
  have ex : V.mem E X := by
    apply sub
    apply q.small.graph (V.refl_bound _) (tq _ q.omega) _
      (fun _ _ _ p r => (map_at g p).symm.trans (map_at g r))
    intro u r
    obtain ⟨i,w,rfl⟩ := g.1 u r
    exact ⟨i,_,w,q.small.map (V.refl_bound _) (tq _ q.omega) (l.2 _ w).2.1
      (fun _ p => s _ ((l.2 _ w).1 _ p)),rfl⟩
  refine ⟨fun _ u => sub _ (s _ u),z,ex,fixedOmegaGraph e a b wx ex g ?_⟩
  intro i iw
  obtain ⟨v,r,_⟩ := l.2 i iw
  exact fixedOmegaGraph e a b wx (f i iw) r (fun _ w => z _ (v _ (r.2 _ w).1))

theorem chartCopy.fixedTarget (c : chartCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (e : Elementary V X Y b) (tx : V.isTrans X) (ty : V.isTrans Y)
    (qx : V.mem (V.app L V.empty) X)
    (dx : V.mem D X)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x) :
    fixedRoom V Y V.omega V.empty (V.app f I) E (V.app f J)
      (V.app b π) (V.app b (V.app L V.empty)) (V.app b D) ∧
    V.mem π X ∧ (∀ x, V.mem x (V.app (V.app f L) V.empty) → V.app b x = x) := by
  have w := V.laws.infinity.1.1
  have tq := c.placed.tree.orig.ranks _ w
  have h := c.placed.hull.c
  obtain ⟨ρ,m,o⟩ := c.enumerateCollapse
  obtain ⟨s,z,ex,eq⟩ := l.liftFixed e tx ty q tq qx h.transitive h.count m o
  have lt := (l.2 _ w).1
  have wx := tx _ qx _ q.omega
  have px := tx _ qx _ (q.small.map (chartCount.subset h.count lt)
    (fun _ r => (q.small.contains h.transitive h.count).1 _ (lt _ r))
    c.rootMap.1 (fun _ u => u))
  have i := (h.maps.1.2 _ c.placed.order).1
  have a := (h.maps.1.2 _ c.placed.arrows).1
  have d : fixedRoom V X V.omega V.empty (V.app f I) E (V.app f J) π (V.app L V.empty) D :=
    fun x _ => tree x
  have im := d.image e tx ty wx (tx _ wx _ w) (s _ i) ex (s _ a) px qx dx
  have nat := actual_selected_omega_fixed e tx ty wx
  rw [nat.1,nat.2 _ w,z _ i,eq,z _ a] at im
  exact ⟨im,px,fun _ u => z _ (lt _ u)⟩

end IU13B2.Dyadic.InternalTree.Loom
