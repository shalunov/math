import B2ReturnMark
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


variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)

include h l symbol d₀ o dt pr in
theorem firstBook.returnStart (e₀ : a₀.ext.mem oo a₀.ext.omega) :
    ∃ m κ N β μ Y Z I J, a₀.ext.mem oo (a₀.ext.app I a₀.ext.empty) ∧
      savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z I J ∧
      ∃ F, returnMark a₀ Q m κ μ Y Z F := by
  obtain ⟨_,_,nodes⟩ := sectionLevels.passes.mpr pr
  have z := a₀.ext.laws.infinity.1.1
  obtain ⟨_,w,_⟩ := nodes _ z
  have r := ((sectionLevels.read _ _ _ _).2 _ w.1 _).mp w.2.1
  obtain ⟨n,u,v,f,t⟩ := entryBack.make w.1 w.2.2 r
  have hn := a₀.emb.inj _ _ (t.2.2.2.2.1.trans a₀.emb.zero.symm)
  have hf := a₀.emb.inj _ _ (t.2.2.2.2.2.1.trans ((rootWord.empty w).trans a₀.emb.zero.symm))
  subst n f
  have hu := noPrefixOfZero t.2.2.1
  have hv := noPrefixOfZero t.2.2.2.1
  subst u v
  obtain ⟨base,β,P,bank,grow⟩ := h.rows l d₀ t
  obtain ⟨U,flt⟩ := earlierFilter.make V δ P
  have us : V.sub U (V.app a₀.H δ) := fun _ q => bank.1 _ ((flt _).mp q).1
  obtain ⟨oj,_,gj,_⟩ := h.arena.large.matching
  have tj := oj.1 _ gj _ h.arena.small
  obtain ⟨e,κ,N,Z,late,hit,fresh,r⟩ := t.prepared l symbol d₀ base oj tj
    V.laws.infinity.1.1 e₀ us
  have up := h.book.admit (at_top _ _) tj (fun _ => rfl) t.1 t.2.1 hit fresh
  have no := h.clears (β:=β) (p:=V.empty) (n:=V.empty) (v:=V.empty) l.1 rfl up fresh
  obtain ⟨μ,Y,k,row⟩ := grow κ fresh.upperWidth.1
  obtain ⟨acc,_⟩ := h.book.earlierAccept oj r (p:=V.empty) (n:=V.empty) (v:=V.empty)
    rfl up bank k row o dt flt l.1 no
  have more := h.book.saveMark oj r (p:=V.empty) (n:=V.empty) (v:=V.empty)
    rfl up bank row flt l.1 no
  have sm := ((h.book.reply _ _ _).mp row.late).2.1
  obtain ⟨I,p⟩ := intrinsic_seed_constant_map (D := a₀.ext.omega) hit.1
  obtain ⟨J,q⟩ := intrinsic_seed_constant_map (D := a₀.ext.omega) ((a₀.emb.mem _ _).mpr sm)
  have eq := map_at p.1.map (p.2 _ z)
  exact ⟨_,κ,N,β,μ,Y,Z,I,J,by rwa [eq],
    ⟨p.1.map,q.1.map,eq.symm ▸ hit.2.1,rfl,⟨κ,N,V.empty,rfl,up,fresh⟩,
      (map_at q.1.map (q.2 _ z)).symm,k,row,acc⟩,more⟩

end IU13B2.Dyadic.InternalTree.Loom
