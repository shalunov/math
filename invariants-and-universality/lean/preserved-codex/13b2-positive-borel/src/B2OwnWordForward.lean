import B2OwnWordAgreement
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


theorem jointState.forward (h : markTower V κ B F X) (G : SharpEMDecoder V)
    (q : sharpEMTicketFrame V B X G.C E T)
    (s : jointState V V.omega V.empty X G.C T x y z Z a b)
    (ix : V.mem i κ) (jy : V.mem j κ) (u : V.atPair z k i) (v : V.atPair Z k j)
    (cx : V.mem x κ) (cy : V.mem y κ)
    (l : shiftGraph V i x L R) (r : shiftGraph V j y U W) :
    ∃ c d, jointState V V.omega V.empty X G.C T L U z Z c d := by
  obtain ⟨ma,mb,eq,ax,by',all⟩ := s
  obtain ⟨n,w,nn,mm⟩ := all _ _ _ u v
  have o := h.regular.1.1
  have z₀ := V.laws.infinity.1.1
  obtain ⟨L',lp,_,r',rr,e⟩ := h.total ix _ cx
  obtain ⟨U',up,_,w',ww,f⟩ := h.total jy _ cy
  obtain rfl := l.unique e (ord_mem o cx)
  obtain rfl := r.unique f (ord_mem o cy)
  obtain ⟨c,m,t⟩ := sharp_assignment_push_exists lp ma
  obtain ⟨d,g,A⟩ := sharp_assignment_push_exists up mb
  refine ⟨c,d,m,g,?_,t.1,A.1,?_⟩
  · intro p pc
    obtain ⟨p',wc,k⟩ := guardShift G q h.trans w z₀ pc
    have ia := k a ma c m _ lp t _ rr
    have ib := k b mb d g _ up A _ ww
    rw [map_at ma nn,map_at ma ax] at ia
    rw [map_at mb mm,map_at mb by'] at ib
    exact (ia e (ord_mem o cx)).symm.trans ((eq _ wc).trans (ib f (ord_mem o cy)))
  intro x' i j l r
  obtain ⟨k',w',u',v'⟩ := all _ _ _ l r
  exact ⟨_,V.laws.infinity.1.2 _ w',t.2 _ _ _ w' rfl u',A.2 _ _ _ w' rfl v'⟩

end IU13B2.Dyadic.InternalTree.Loom
