import B2OwnReplySupply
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



theorem returnStock.shift
    (r₀ : returnStock V D t δ K L j c q r Z₀ Z₁)
    (e : Elementary V D T i) (a : V.isTrans D) (b : V.isTrans T)
    (g : ∀ n, V.mem (t n) D) (fix : ∀ n, V.app i (t n) = t n)
    (hd : V.mem δ D) (kd : V.mem K D) (ld : V.mem L D) (jd : V.mem j D)
    (cd : V.mem c D) (qd : V.mem q D) (rd : V.mem r D) (sd : V.mem Z₀ D) (vd : V.mem Z₁ D) :
    returnStock V T t (V.app i δ) (V.app i K) (V.app i L) (V.app i j) (V.app i c)
      (V.app i q) (V.app i r) (V.app i Z₀) (V.app i Z₁) := by
  have law : returnStock V T (V.app i ∘ t) (V.app i δ) (V.app i K) (V.app i L)
      (V.app i j) (V.app i c) (V.app i q) (V.app i r) (V.app i Z₀) (V.app i Z₁) :=
    ((innerEmbedding.ofFull e a b).read (returnStock.ticket V)
      (push δ (push K (push L (push j (push c (push q (push r (push Z₀ (push Z₁ t))))))))) (by
        rintro (_|_|_|_|_|_|_|_|_|n)
        · exact hd
        · exact kd
        · exact ld
        · exact jd
        · exact cd
        · exact qd
        · exact rd
        · exact sd
        · exact vd
        exact g n)).mp r₀
  rwa [show V.app i ∘ t = t from funext fix] at law

theorem storedCut.collected
    (path : storedCut V D T i' δ a₀.H κ ρ) (s : Inaccessible V κ)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (sym : lowerSymbol G c) (b₁ : lowerBendCode G q) (a₁ : bendArgs V Z₀ c)
    (test : fullSymbol G Z₂) (b₂ : bendSymbol G r) (a₂ : bendArgs V Z₁ Z₂)
    (low₀ : V.mem Z₀ (V.app a₀.H κ)) (low₁ : V.mem Z₁ (V.app a₀.H κ))
    (kd : V.mem K D) (ld : V.mem L D) (jd : V.mem j D) :
    returnStock V T (readKit G) δ (V.app i' K) (V.app i' L) (V.app i' j) c q r Z₀ Z₁ := by
  have p := path.path
  have kδ := l.1.1.1.1 _ path.small _ path.below
  obtain ⟨H₁,v₁⟩ := a₀.levelsOk.restrict l.1.1.1 kδ
  have eq := a₀.levelsOk.agree v₁ l.1.1.1 (below_top kδ) (at_top _ _)
  have sub := p.source _ (p.root.contains _ (column_level a₀.levelsOk kδ))
  have fix := path.low s
  rw [eq] at fix sub low₀ low₁
  have lo := readKit.low G (rowLimit.card s.1 v₁ s.2.1)
  have y := v₁.trans s.1.1 (at_top _ _) _ (column_codes G s v₁)
  have o := h.returnStockAt l d₀ sym b₁ a₁ test b₂ a₂ p.root.contains p.source ld
  have z := o.shift p.arrow p.source p.target (fun n => sub _ (lo n)) (fun n => fix _ (lo n))
    p.height kd ld jd (sub _ (y _ sym.1)) (sub _ (y _ b₁.1)) (sub _ (y _ b₂.1))
    (sub _ low₀) (sub _ low₁)
  rwa [p.fixed,fix _ (y _ sym.1),fix _ (y _ b₁.1),fix _ (y _ b₂.1),fix _ low₀,fix _ low₁] at z


end IU13B2.Dyadic.InternalTree.Loom
