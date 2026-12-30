import B2FirstBookLetter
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

/- One genuine policy continuation. This is the old first-player offer
    and the new reply is in the shifted legality graph. -/
include h in
theorem firstBook.retained
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (l : Woodin V δ) (s₀ : entrySymbol G c) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : entryBack a₀.emb ξ X xx yy ii ww (V.succ n) u v T)
    (fs : V.Map f n ξ) (ft : V.sub f T)
    (pn : V.mem p V.omega) (nw : V.mem n V.omega)
    (k₀ : a₀.ext.mem kk a₀.ext.omega) (k₁ : a₀.ext.mem (a₀.emb.j p) (a₀.ext.succ kk))
    (k₂ : a₀.ext.mem (a₀.emb.j n) (a₀.ext.succ kk))
    (k₃ : a₀.ext.mem (a₀.ext.app II kk) a₀.ext.omega)
    (prev : ∃ η₀ i b T, moveTag a₀.ext (a₀.ext.app a₀.F (a₀.ext.app II (a₀.emb.j p))) η₀ i (a₀.emb.j n) b T ∧
      takeBits a₀.ext (a₀.emb.j v) (a₀.emb.j n) b)
    (val : a₀.emb.j (V.ordered μ Y) = a₀.ext.app JJ (a₀.emb.j p))
    (row : highRow G a₀ d X f τ W A₀ j i L β μ Y)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) (o : V.Ordinal θ) (dt : V.mem δ θ) :
    ∃ e m κ N β' μ' Y' Z, a₀.ext.mem oo e ∧ V.mem μ κ ∧
      a₀.ext.atPair RR (a₀.ext.app PP (a₀.ext.succ kk)) (a₀.ext.app a₀.F e) ∧
      retainedOffer G a₀ d c X ξ τ W A₀ K L xx II JJ kk (a₀.emb.j m) ∧
      settledLetter G a₀ d c X τ W A₀ j i K L Q θ T (V.succ n) p u v m κ N β' μ' Y' Z e ∧
      ∀ y, ¬rivalOccurrence V ξ j K L T m (V.succ n) κ y := by
  obtain ⟨time,tw,after,prevTime⟩ :
      ∃ a, a₀.ext.mem a a₀.ext.omega ∧ (oo = a ∨ a₀.ext.mem oo a) ∧
        (a₀.ext.app II kk = a ∨ a₀.ext.mem (a₀.ext.app II kk) a) := by
    rcases a₀.ext.omega_ord.2.2 _ _ e₀ k₃ with eq|lt|lt
    · exact ⟨_,k₃,.inl eq,.inl rfl⟩
    · exact ⟨_,k₃,.inr lt,.inl rfl⟩
    exact ⟨_,e₀,.inl rfl,.inr lt⟩
  obtain ⟨e,m,κ,N,b',s,r,z',late,wide,sl,none⟩ :=
    h.letter l s₀ d₀ w pn tw row.large o dt
  have keep := sl
  obtain ⟨hit,mg,eq,up,rc,_⟩ := sl
  have le (x) (t : x = time ∨ a₀.ext.mem x time) : a₀.ext.mem x e :=
    t.elim (fun g => g.symm ▸ late) (fun g => (ord_mem a₀.ext.omega_ord hit.1).1 _ late _ g)
  have ch : retainedOffer G a₀ d c X ξ τ W A₀ K L xx II JJ kk (a₀.emb.j m) := by
    unfold moveTag at mg
    exact ⟨p,n,u,v,f,T,_,κ,μ,N,Y,j,pn,k₁,nw,k₂,fs,w.2.1,ft,
      by rw [w.2.2.2.2.1]; exact w.2.2.2.2.2.2.1,prev,val,rfl,wide,row.late,
      congrArg a₀.emb.j mg,by rw [← mg]; exact up,rc⟩
  refine ⟨e,m,κ,N,b',s,r,z',le _ after,wide,?_,ch,keep,none⟩
  refine (z.later _ _ k₀ (a₀.table.1.2 _ hit.1).1).mpr ⟨?_,.inr (eq.symm ▸ ch)⟩
  rw [hit.2.2.1]
  exact hit.2.2.2 _ (le _ prevTime)


end IU13B2.Dyadic.InternalTree.Loom
