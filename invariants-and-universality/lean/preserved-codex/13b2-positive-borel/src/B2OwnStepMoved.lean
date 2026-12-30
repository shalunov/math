import B2OwnStepResume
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



theorem bookResume.shift (r : bookResume V D t X ξ K L j c b)
    (e : Elementary V D T i) (a : V.isTrans D) (b₁ : V.isTrans T)
    (g : ∀ n, V.mem (t n) D) (fix : ∀ n, V.app i (t n) = t n)
    (X₀ : V.mem X D) (ξ₀ : V.mem ξ D) (K₀ : V.mem K D)
    (L₀ : V.mem L D) (j₀ : V.mem j D) (c₀ : V.mem c D) (b₀ : V.mem b D) :
    bookResume V T t (V.app i X) (V.app i ξ) (V.app i K) (V.app i L) (V.app i j) (V.app i c) (V.app i b) := by
  have law : bookResume V T (V.app i ∘ t)
      (V.app i X) (V.app i ξ) (V.app i K) (V.app i L) (V.app i j) (V.app i c) (V.app i b) :=
    ((innerEmbedding.ofFull e a b₁).read (bookResume.ticket V)
      (push X (push ξ (push K (push L (push j (push c (push b t)))))))
      (by
        rintro (_|_|_|_|_|_|_|n)
        · exact X₀
        · exact ξ₀
        · exact K₀
        · exact L₀
        · exact j₀
        · exact c₀
        · exact b₀
        exact g n)).mp r
  rwa [show V.app i ∘ t = t from funext fix] at law

theorem bookResume.use (r : bookResume V D t X ξ K L j c b)
    (a : V.isTrans D) (l : V.mem L D) (w : V.atPair L (V.ordered f (V.ordered μ Y)) j) :
    V.mem f D ∧ resumesAt V D t X ξ K f j μ Y c b := by
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y a
  have m := (split (a _ l _ w)).1
  have u := split m
  have v := split u.2
  exact ⟨u.1,r _ u.1 _ v.1 _ v.2 _ u.2 _ m rfl rfl w⟩

theorem storedCut.bookResumeAt
    (path : storedCut V D T i' δ a₀.H κ ρ) (s : Inaccessible V κ)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (sym : entrySymbol G c) (test : nextSymbol G Z₂)
    (xd : V.mem X D) (yd : V.mem ξ D) (kd : V.mem K D) (ld : V.mem L D) (jd : V.mem j D)
    (tree : ∀ a b, V.sub a V.omega → V.sub b V.omega → levelTree V ξ (sectionLevels V X a b)) :
    bookResume V T (readKit G) (V.app i' X) (V.app i' ξ) (V.app i' K) (V.app i' L)
      (V.app i' j) c Z₂ := by
  have p := path.path
  have l := p.root.large
  have kδ := l.1.1.1 _ path.small _ path.below
  obtain ⟨H₁,v₁⟩ := a₀.levelsOk.restrict l.1.1 kδ
  have eq := a₀.levelsOk.agree v₁ l.1.1 (below_top kδ) (at_top _ _)
  have sub := p.source _ (p.root.contains _ (column_level a₀.levelsOk kδ))
  have fix := path.low s
  rw [eq] at fix sub
  have lo := readKit.low G (rowLimit.card s.1 v₁ s.2.1)
  have y := v₁.trans s.1.1 (at_top _ _) _ (column_codes G s v₁)
  have z := h.resumes l sym test p.root p.source xd kd tree
  have q := z.shift p.arrow p.source p.target (fun n => sub _ (lo n)) (fun n => fix _ (lo n))
    xd yd kd ld jd (sub _ (y _ sym.1)) (sub _ (y _ test.1))
  rwa [fix _ (y _ sym.1),fix _ (y _ test.1)] at q


end IU13B2.Dyadic.InternalTree.Loom
