import B2CompactBook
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


/-- No assumption that every purported assignment in E is a correct
    code. Only honest rows reached by the display and the successive
    quantified pushes are needed. -/
theorem savedLight.agree
    (h : savedLight G D U E T)
    (a : ∀ c f, V.mem c G.C → V.Map f V.omega U →
      (V.atPair R c f ↔ sharpEMClause G U V.empty R c f))
    (cc : V.mem c G.C) (pe : V.mem p E)
    (m : V.Map f V.omega U) (r : lightRow V D V.empty V.omega U p f) :
    lightTrue V D V.empty V.omega U T c p ↔ V.atPair R c f := by
  obtain ⟨B,b⟩ := V.cut V.omega
    (push G.C (push G.K (push E (push T (push R (push U
      (push D (push V.empty (V.env V.omega)))))))))
    (fun s => ∃ c p f, V.mem c (s 1) ∧ V.atPair (s 2) c (s 0) ∧ V.mem p (s 3) ∧
      V.Map f (s 9) (s 6) ∧ lightRow V (s 7) (s 8) (s 9) (s 6) p f ∧
      ¬(lightTrue V (s 7) (s 8) (s 9) (s 6) (s 4) c p ↔ V.atPair (s 5) c f))
    (by unfold lightRow lightTrue lightShift lightCell lightStamp; sets16410)
  change ∀ n, V.mem n B ↔ V.mem n V.omega ∧
    ∃ d q g, V.mem d G.C ∧ V.atPair G.K d n ∧ V.mem q E ∧ V.Map g V.omega U ∧
      lightRow V D V.empty V.omega U q g ∧
      ¬(lightTrue V D V.empty V.omega U T d q ↔ V.atPair R d g) at b
  by_contra bad
  obtain ⟨n,v,min₀⟩ := V.laws.foundation _ (nonempty_set ((b _).mpr
    ⟨(G.rank.2 _ cc).1,c,p,f,cc,(G.rank.2 _ cc).2,pe,m,r,bad⟩))
  obtain ⟨_,d,q,g,z,t,y,u,k,no⟩ := (b _).mp v
  obtain rfl := map_at G.rank t
  apply no
  rw [h.2 _ z _ y,a _ _ z u]
  refine k.clause u y h.1 ?_
  intro i ci lt x xe v h₁ s₁
  by_contra different
  exact min₀ _ (G.decrease _ _ z ci lt) ((b _).mpr
    ⟨(G.rank.2 _ ci).1,i,x,v,ci,(G.rank.2 _ ci).2,xe,h₁,s₁,different⟩)

end IU13B2.Dyadic.InternalTree.Loom
