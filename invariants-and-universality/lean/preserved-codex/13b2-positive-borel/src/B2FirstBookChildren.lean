import B2FirstBookSource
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

variable {C EL ER ML MR Fl Fr Bdy : V.obj}

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)

/-- A specific child with an old retained offer, a shifted answer
    and a lower realization for the next continuation. -/
def initialChild (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j i K L Q θ : V.obj) (x y I J e : a.ext.obj) (m κ : V.obj) :=
  a.ext.mem (a.ext.app I a.ext.empty) e ∧
  a.ext.mem (a.ext.app (a.emb.j d) (a.ext.app a.F (a.ext.app I a.ext.empty)))
    (a.ext.app (a.emb.j d) (a.ext.app a.F e)) ∧
  retainedOffer G a d c X ξ τ W A K L x I J a.ext.empty (a.emb.j m) ∧
  ∃ u v f N β μ Y Z w,
    entryBack a.emb ξ X x y (a.emb.j (V.succ V.empty)) w (V.succ V.empty) u v f ∧
    settledLetter G a d c X τ W A j i K L Q θ f (V.succ V.empty) V.empty u v m κ N β μ Y Z e ∧
    ∀ b, ¬rivalOccurrence V ξ j K L f m (V.succ V.empty) κ b

include h l symbol d₀ o dt in
theorem firstBook.children
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)
    (nd : V.mem ν δ) :
    ∃ e m' κ', V.mem ν κ' ∧ V.mem μ κ' ∧ V.mem κ' δ ∧
      initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ e m' κ' := by
  obtain ⟨u,v,f,w,entry⟩ := projection_first_child pr
  obtain ⟨im,_,seen,tag,_,read,_,row,_⟩ := st
  have z := a₀.ext.laws.infinity.1.1
  obtain ⟨clock,ok,gt⟩ := lengthRead.visible d₀ (im.2 _ z).1 row.large l.1
  obtain ⟨e,m',κ',N',β',μ',Y',Z',after,above,hit,cl⟩ :=
    h.letter l symbol d₀ entry V.laws.infinity.1.1 ok nd o dt
  have sl := hit
  obtain ⟨r,mt,_,up,rec₁,_⟩ := hit
  obtain ⟨late,k⟩ := gt _ _ r.1 after r.2.2.2
  have ew : a₀.ext.mem (a₀.emb.j V.empty) (a₀.ext.succ a₀.ext.empty) := by
    rw [a₀.emb.zero]; exact at_top _ _
  refine ⟨e,m',κ',above,k,rec₁.upperWidth.1,late,?_,?_,u,v,f,N',β',μ',Y',Z',w,entry,sl,cl⟩
  · rw [r.2.2.1]
    exact r.2.2.2 _ late
  refine ⟨V.empty,V.empty,u,v,V.empty,f,_,κ',μ,N',Y,j,V.laws.infinity.1.1,ew,
    V.laws.infinity.1.1,ew,blankWord V ξ,entry.2.1,fun _ t => (V.laws.empty_spec _ t).elim,
    entry.2.2.2.2.2.2.1,?_,by rw [a₀.emb.zero]; exact read,rfl,k,row.late,
    congrArg a₀.emb.j mt,?_,rec₁⟩
  · rw [a₀.emb.zero,seen,← a₀.emb.zero]
    exact ⟨_,_,_,_,(moveTag.lift a₀.emb).mpr tag,by
      rw [a₀.emb.zero]
      exact fun i => iff_of_false (a₀.ext.laws.empty_spec _) (fun h => a₀.ext.laws.empty_spec _ h.1)⟩
  unfold moveTag at mt
  rwa [← mt]


end IU13B2.Dyadic.InternalTree.Loom
