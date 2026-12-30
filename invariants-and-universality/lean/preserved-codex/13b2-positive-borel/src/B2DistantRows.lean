import B2DistantCombine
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


theorem chartLists.coverOmega (h : chartLists V X) (cl : omegaRosterClosed V X)
    (e : Elementary V X T j) (ty : V.isTrans T) (span : NominalSpan V X T j I)
    (ib : V.sub I B) (eb : V.mem V.empty B)
    (m : V.Map y V.omega T) (r : V.Map f B B) (id₀ : ∀ x, V.mem x B → V.app f x = x) :
    supportedGraph V X V.omega j y f B B := by
  have eq {x} (b : V.mem x B) : V.atPair f x x := by
    have a := (r.2 _ b).2
    rwa [id₀ _ b] at a
  intro k km
  obtain ⟨t,p⟩ := m.2 _ km
  rcases span _ t with ⟨x,xm,l⟩|⟨g,s,gm,si,_,gs,one⟩
  · have z := V.laws.infinity.1.1
    have ez := h.trans _ h.omega _ z
    have a := cl.small h
    have w := a.ordered ez xm
    have b := a.pair w w
    refine ⟨_,eb,_,eb,eq eb,_,b,_,_,(e.1.2 _ b).2,p,?_⟩
    rw [e.pair h.trans ty b,e.ordered h.trans ty w,
      (actual_selected_omega_fixed e h.trans ty h.omega).2 _ z,l]
    exact ⟨(V.laws.pair_spec _ _ _).mpr (.inl rfl),fun y' q' =>
      (ordered_inj (M:=V) (((V.laws.pair_spec _ _ _).mp q').elim id id)).2⟩
  have sb := ib _ si
  exact ⟨_,sb,_,sb,eq sb,_,gm,_,_,(e.1.2 _ gm).2,p,gs,one⟩

end IU13B2.Dyadic.InternalTree.Loom
