import B2ShiftCopySquare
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

theorem rawFactor.support {a : localMove V δ W H κ ℓ θ R Y j A}
    (p : rawFactor a i) (sub : V.sub κ A) :
    ∀ x, V.mem x ℓ → V.mem x a.T ∧ V.app i x = x := by
  have h := a.issuer
  apply fixed_on_covered a.after p.el (ord_mem h.h.1.1 h.ellδ).1
  obtain ⟨_,_,D,_,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen h
    a.before a.after a.step.1 a.edge
  have d := o.seeds.coordinates
  intro x hx
  obtain ⟨s,si,zero,entry⟩ := oneSeedAt d hx
  obtain ⟨g,m,read⟩ := coordReads.select (d.stock _ si) sub zero
  have accept := (c.scalar s si g (((o.diagrams.rows _ si).2.stock _).mpr m)).1
  refine ⟨_,(a.edge.map.2 _ accept).1,(p.eval _ _ accept).trans ?_⟩
  have low := issuer_below h
  have tr := h.r.trans h.θo (at_top _ _)
  have ds := (d.domains.2 _ si).1
  have gr := low _ (rank_map_mem h.h h.v ds h.ax m)
  have sy := (o.sections _ si).1
  have val := (elementary_literal_map_image h.el tr h.ty (low _ ds) (low _ h.ax) gr m).2 _ sy
  have z := (ord_mem h.h.1.1 h.kδ).1 _ h.ωκ _ V.laws.infinity.1.1
  have zk := h.v.ordinals h.h.1.1 (at_top _ _) _ h.kδ
  have hit := coordReads.image h.el tr h.ty gr (tr _ (low _ zk) _ z) read
    (h.ty _ (h.el.1.2 _ (low _ ds)).1 _ sy) (h.ty _ (h.el.1.2 _ (low _ h.ax)).1 _ val.1) val.2
  rw [h.fixed _ z] at hit
  exact (map_at (d.labels _ si) hit).symm.trans (map_at (d.labels _ si) entry)

theorem splitCopy.support {a : localMove V δ W H κ ℓ θ R Y j A}
    {b : localMove V δ W H κ ℓ θ R Y j B} (t : splitCopy a b π σ τ)
    (p : Elementary V A B π) (k : V.mem κ A)
    (fix : ∀ x, V.mem x κ → V.app π x = x) :
    ∀ x, V.mem x ℓ → V.mem x a.T ∧ V.mem x b.T ∧ V.app τ x = x := by
  obtain ⟨i,u,old,new,img,sq⟩ := t.factors
  have sub := a.before _ k
  have left := old.support sub
  have right := new.support (fun x h => fix _ h ▸ (p.1.2 _ (sub _ h)).1)
  have m := a.issuer
  have tr := m.r.trans m.θo (at_top _ _)
  have inc := issuer_below m
  have ax := inc _ m.ax
  have px := inc _ (rank_map_mem m.h m.v m.ax b.issuer.ax p.1)
  have kx := tr _ ax _ k
  have test : Adm V (fun Z v => ∀ x, V.mem x Z → V.mem x (v 0) →
      graphIn V Z (v 1) x x) :=
    ((Emb.member V 3 0).imp (graphIn_adm V 1 3 3 (by decide) (by decide) (by decide))).all 3
  have dst := (m.el.transfer3 test kx px kx).mp (by
    intro x xx v
    apply (graphIn_iff tr px xx xx).mpr
    exact Eq.mp (congrArg (V.atPair π x) (fix x v)) (p.1.2 _ (sub _ v)).2)
  intro x xl
  obtain ⟨v,l⟩ := left _ xl
  obtain ⟨z,r⟩ := right _ xl
  have xj := (m.el.map_ordinal m.ty kx (ord_mem m.h.1.1 m.kδ)).1 _ m.jump _
    (below_top (below_top (below_top xl)))
  have xy := m.ty _ (m.el.1.2 _ kx).1 _ xj
  have atx := (graphIn_iff m.ty (m.el.1.2 _ px).1 xy xy).mp (dst _ xy xj)
  refine ⟨v,z,new.el.2.1 _ _ (t.elementary.1.2 _ v).1 z ?_⟩
  rw [sq _ v,l,map_at img.1 atx,r]

end IU13B2.Dyadic.InternalTree.Loom
