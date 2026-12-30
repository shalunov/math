import B2OwnReplyRule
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



theorem lowerRequest.across
    (h : lowerRequest V T (readKit G) ν N χ z) (d : sharedRank V T B w)
    (s : stageTower V B) (a : segmentTower V T V.omega) (b : segmentTower V B V.omega)
    (o : V.Ordinal w) (x : V.mem w T) (y : V.mem w B)
    (e : widthGuard V T V.omega w) (g : widthGuard V B V.omega w)
    (r : V.isTrans T) (t₁ : V.isTrans B) (q : V.mem χ w) :
    lowerRequest V B (readKit G) ν N χ z := by
  obtain ⟨cell,A,ax,m,p⟩ := h
  have lev := d.matchLevel s a b o x y e g r t₁ (o.1 _ q _ cell.1) ax m
  exact ⟨(cell.cross d s a b o x y e g r t₁ q).1,A,lev.1,lev.2,p⟩

theorem returnLaw.shift (r : returnLaw V D t δ Q c)
    (e : Elementary V D T i) (a : V.isTrans D) (b : V.isTrans T)
    (g : ∀ n, V.mem (t n) D) (fix : ∀ n, V.app i (t n) = t n)
    (hd : V.mem δ D) (qd : V.mem Q D) (cd : V.mem c D)
    (eq : V.app i δ = δ) (ec : V.app i c = c) :
    returnLaw V T t δ (V.app i Q) c := by
  have law : returnLaw V T (V.app i ∘ t) (V.app i δ) (V.app i Q) (V.app i c) :=
    ((innerEmbedding.ofFull e a b).read (returnLaw.ticket V)
      (push δ (push Q (push c t))) (by
        rintro (_|_|_|n)
        · exact hd
        · exact qd
        · exact cd
        exact g n)).mp r
  rwa [show V.app i ∘ t = t from funext fix,eq,ec] at law

theorem storedCut.answerLaw
    (path : storedCut V D T i' δ a₀.H κ ρ) (s : Inaccessible V κ)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (sym : lowerSymbol G c) (qd : V.mem Q D) :
    returnLaw V T (readKit G) δ (V.app i' Q) c := by
  have p := path.path
  have l := p.root.large
  have kδ := l.1.1.1 _ path.small _ path.below
  obtain ⟨H₁,v₁⟩ := a₀.levelsOk.restrict l.1.1 kδ
  have eq := a₀.levelsOk.agree v₁ l.1.1 (below_top kδ) (at_top _ _)
  have sub := p.source _ (p.root.contains _ (column_level a₀.levelsOk kδ))
  have fix := path.low s
  rw [eq] at fix sub
  have lo := readKit.low G (rowLimit.card s.1 v₁ s.2.1)
  have y := v₁.trans s.1.1 (at_top _ _) _ (column_codes G s v₁) _ sym.1
  exact (h.returnLawAt l sym p.root p.source).shift p.arrow p.source p.target
    (fun n => sub _ (lo n)) (fun n => fix _ (lo n)) p.height qd (sub _ y) p.fixed (fix _ y)


end IU13B2.Dyadic.InternalTree.Loom
