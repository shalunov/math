import B2FixedTreeSeeds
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

theorem fixedLevels.ordinal (p : fixedLevels V L I J U F Q L')
    (aq : V.mem α Q) (o : V.Ordinal α) (iw : V.mem i V.omega) :
    V.mem α (V.app L' i) := by
  have d := p.frame.diagram
  have z := V.laws.infinity.1.1
  have s := p.frame.root _ iw
  obtain ⟨j,r⟩ := d.arrow _ _ z iw s
  have e := d.admissible _ _ _ z iw s r
  have t := p.inside _ z
  have v := p.value _ _ _ z iw s r
  rw [p.start] at t v
  have x := d.ranks _ z
  have a := x _ t _ aq
  have m := (e.mem_iff a t).mpr aq
  rw [v] at m
  have y := d.ranks _ iw
  rcases V.ord_compare o (e.map_ordinal y a o) with u|u
  · have b := V.laws.ext _ _ (fun i => Iff.intro (e.ordinal_sub_image x y a o i) (u i))
    rwa [b]
  exact p.trans _ iw _ m _ u

def fixedMove (V : ZFCModel.{0}) (Q X Z Y j : V.obj) :=
  (Y = X ∧ ∀ x, V.mem x X → V.app j x = x) ∨
  ∃ a : issuedEdge V X Y j, seedClosed V a.κ X ∧ V.sub a.I Z ∧ V.mem a.ℓ Q

theorem fixedLevels.step {J' : V.obj} (p : fixedLevels V L I J U F Q L')
    (c : fixedClosed V (V.app L V.empty) Q) (w : V.mem V.omega Q)
    (g : OriginalTreeDiagram V L' I J' F')
    (d : fixedOver V L' I J' L J U F)
    (nw : V.mem n V.omega) (u : chartPred V I k n) (a : StageArrow V J k (V.succ n) j)
    (a' : StageArrow V J' k (V.succ n) f)
    (l : fixedMove V Q (V.app L k) (V.app L n) (V.app L (V.succ n)) j) :
    chartStep V (V.app L' k) (V.app L' n) (V.app L' (V.succ n)) f := by
  have y := p.frame.diagram
  have kw := (u.early p.frame.forward nw).1
  have sw := V.laws.infinity.1.2 _ nw
  have z : TreeStep V I k (V.succ n) := .inr u.1
  have e := y.admissible _ _ _ kw sw z a
  have m := (g.admissible _ _ _ kw sw z a').1
  obtain ⟨t,r⟩ := d.acts _ _ _ _ kw sw z a' a
  have t' := p.inside _ kw
  rcases l with ⟨_,eq⟩|⟨b,se,lab,low⟩
  · exact .inl ⟨t.symm.trans (eq _ t'),fun x h =>
      (r _ h).symm.trans (eq x (y.ranks _ kw _ t' _ h))⟩
  have ol := ord_mem b.issuer.h.1.1 b.issuer.ellδ
  have sub := p.ordinal low ol kw
  have sm := p.trans _ kw _ sub _ b.issuer.kell
  obtain ⟨h,v⟩ := p.closed c w kw
  obtain ⟨h',v'⟩ := p.closed c w nw
  have cl := h.seeds (y.ranks _ kw) (p.trans _ kw) t' v sm se
  have stock := h'.labels (p.trans _ nw) v' (p.ordinal low ol nw) lab (by
    intro x s
    obtain ⟨i,q,m'⟩ := ((b.edge.labels _).mp s).1
    exact ⟨_,q,m'.map⟩)
  rw [← t] at m ⊢
  let z' := b.asMove (y.ranks _ kw) (y.ranks _ sw) e
  obtain ⟨b',n',_,i',_⟩ := z'.onCut t' ⟨_,v⟩ m (fun x h => (r x h).symm)
  exact .inr ⟨b',n'.symm ▸ cl,i'.symm ▸ stock⟩

end IU13B2.Dyadic.InternalTree.Loom
