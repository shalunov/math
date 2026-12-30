import B2CarriedProposal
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


def letterRequest (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj)
    (c m ν p k n u v N χ z : V.obj) :=
  proposedWord V D t c m ν p k n u v N ∧ carriedCell V D t ν N χ z ∧
  ∃ C, V.mem C D ∧ stageLevel V D χ C ∧ V.mem m C

theorem letterRequest.ticket (V : ZFCModel.{0}) (e : Nat → Nat) (c m ν p k n u v b χ z : Nat) :
    relativeTicket V (fun X s => letterRequest V X (s ∘ e) (s c) (s m) (s ν) (s p)
      (s k) (s n) (s u) (s v) (s b) (s χ) (s z)) := by
  unfold letterRequest
  apply relativeTicket.both
  · exact proposedWord.ticket V e c m ν p k n u v b
  apply relativeTicket.both
  · exact carriedCell.ticket V e ν b χ z
  apply relativeTicket.some
  exact (stageLevel.ticket V (χ+1) 0).both (relativeTicket.mem V (m+1) 0)

theorem letterRequest.across
    (h : letterRequest V T (readKit G) c m ν p k n u v N χ z) (d : sharedRank V T B w)
    (s : stageTower V B) (a : segmentTower V T V.omega) (b : segmentTower V B V.omega)
    (o : V.Ordinal w) (x : V.mem w T) (y : V.mem w B)
    (e : widthGuard V T V.omega w) (g : widthGuard V B V.omega w)
    (r : V.isTrans T) (t₁ : V.isTrans B) (q : V.mem χ w) :
    letterRequest V B (readKit G) c m ν p k n u v N χ z := by
  obtain ⟨prop,cell,C,ct,stage,m₀⟩ := h
  have lev := d.matchLevel s a b o x y e g r t₁ q ct stage
  obtain ⟨new,nb⟩ := cell.cross d s a b o x y e g r t₁ q
  have small := t₁ _ lev.1 _ m₀
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y t₁
  obtain ⟨⟨A,_,B₀,_,h₀,_,tag⟩,nω,eq,u₀,v₀,⟨E,et,level,ok⟩,x₀,_,hit,payload⟩ := prop
  obtain ⟨rfl,rfl,rfl,rfl⟩ := tag
  have first₀ := (split small).2
  have second₀ := (split first₀).1
  have end₀ := (split second₀).2
  have l := d.matchLevel s a b o x y e g r t₁ (o.1 _ q _ cell.1) et level
  exact ⟨⟨⟨_,first₀,_,second₀,_,end₀,rfl,rfl,rfl,rfl⟩,nω,eq,u₀,v₀,
    ⟨E,l.1,l.2,ok⟩,x₀,(split (t₁ _ nb _ hit)).2,hit,payload⟩,new,C,lev.1,lev.2,m₀⟩

end IU13B2.Dyadic.InternalTree.Loom
