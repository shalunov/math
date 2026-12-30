import B2SubtreeEdge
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


theorem fixedLevels.subtree {J' : V.obj} (p : fixedLevels V L I J U F Q L')
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H)
    (x : V.app L V.empty = V.app H κ) (a : Inaccessible V η)
    (b : IU13B1.Large.levels V η W) (y : Q = V.app W η)
    (g : OriginalTreeDiagram V L' I J' F')
    (d : fixedOver V L' I J' L J U F)
    (u : subtreeMoves V L I J Q) :
    subtree V L' I J' (V.sUnion U) F' := by
  have ar := p.frame
  have c : fixedClosed V (V.app L V.empty) Q := y.symm ▸ fixedClosed.rank a b _
  have w : V.mem V.omega Q := y.symm ▸ rank_omega_mem a b
  refine ⟨⟨p.domain,g,ar.forward,ar.trans,ar.pred,ar.root⟩,?_⟩
  intro n k f nw s r
  have kw := (s.early ar.forward nw).1
  have sw := V.laws.infinity.1.2 _ nw
  have z : TreeStep V I k (V.succ n) := .inr s.1
  obtain ⟨j,t⟩ := ar.diagram.arrow _ _ kw sw z
  rcases u _ _ _ nw s t with l|⟨δ,W',H',μ,ℓ,θ,R,Y,i,e,lab,low,D,B,q,j₁,l⟩
  · exact .inl (p.step c w g d nw s t r l)
  have ol := ord_mem e.issuer.h.1.1 e.issuer.ellδ
  have sm := p.trans _ kw _ (p.ordinal low ol kw) _ e.issuer.kell
  have o := p.surround h v x a b y g kw
  obtain ⟨cl,wn⟩ := p.closed c w nw
  have labels := cl.labels (p.trans _ nw) wn (p.ordinal low ol nw) lab l.line.2.2.2
  obtain ⟨eq,act⟩ := d.acts _ _ _ _ kw sw z r t
  have m := (g.admissible _ _ _ kw sw z r).1
  rw [← eq] at m ⊢
  obtain ⟨e',sl,D',B',q',j₂,l',_⟩ := l.onCut o sm (p.trans _ kw) m (fun x m => (act x m).symm)
  exact .inr ⟨_,_,_,_,_,_,_,_,_,e',sl.labels.symm ▸ labels,trivial,D',B',q',j₂,l'⟩

theorem fixedFrame.subtreeCut (d : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H)
    (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (m : V.mem η κ) (u : subtreeMoves V L I J (V.app H η)) :
    ∃ L' J', V.app L' V.empty = V.app H η ∧ chartBase V (V.app L' V.empty) ∧
      subtree V L' I J' (V.sUnion U) (V.power (V.sUnion F)) ∧ fixedOver V L' I J' L J U F := by
  obtain ⟨R,r⟩ := v.restrict h.1.1 m
  have eq := v.agree r h.1.1 (below_top m) (at_top _ _)
  have i : V.mem (V.app H η) (V.app L V.empty) := by
    rw [x]
    exact (v.2 _ (at_top _ _) _).mpr ⟨_,m,fun _ y => y⟩
  obtain ⟨L',p⟩ := d.cut i (v.trans h.1.1 (below_top m))
  obtain ⟨J',g,b,_⟩ := p.diagram
  exact ⟨L',J',p.start,(p.start.trans eq).symm ▸ chartBase.rank a r,
    p.subtree h v x a r eq g b u,b⟩

end IU13B2.Dyadic.InternalTree.Loom
