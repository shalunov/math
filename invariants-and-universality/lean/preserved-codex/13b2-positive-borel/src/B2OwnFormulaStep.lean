import B2OwnFormulaReturn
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



def deskStep (V : ZFCModel.{0}) (o A B T j ℓ z r w : V.obj) :=
  ∃ μ η I K F E W q C Y N U σ X,
    deskArrow V o A T j μ ℓ I K F E W q ∧
    deskCut V o C μ ℓ j I K F E W q Y N U σ ∧
    V.mem K C ∧ (∃ y, V.atPair N K y ∧ V.sub I y) ∧
    V.mem C A ∧ V.mem η A ∧ stageLevel V A η C ∧ V.Ordinal η ∧
    widthGuard V A o η ∧ V.mem μ η ∧ (r ≠ z → V.mem η w) ∧
    V.mem Y B ∧ V.mem N B ∧ V.mem ℓ B ∧ V.mem I B ∧ V.Ordinal ℓ ∧
    widthGuard V B o ℓ ∧ V.mem X B ∧ stageLevel V B ℓ X ∧ V.mem X T ∧ stageLevel V T ℓ X

theorem deskStep.form (V : ZFCModel.{0}) (o a b c j l z r w : Nat) :
    V.D (fun s => deskStep V (s o) (s a) (s b) (s c) (s j) (s l) (s z) (s r) (s w)) := by
  unfold deskStep Ne
  repeat' first | apply deskArrow.form | apply deskCut.form | apply stageLevel.form | apply deskOrdinal.form | apply widthGuard.definable | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.some

theorem deskStep.read :
    deskStep V V.omega A B T j ℓ z r w ↔
    widthStep V A B T j ℓ (fun t => r ≠ z → V.mem t w) := by
  constructor
  · rintro ⟨μ,η,I,K,F,E,W,q,C,Y,N,U,σ,X,a,b,c,⟨_,g,h⟩,m,n,v,o,d,l,k⟩
    have p := deskArrow.read.mp a
    have e := (deskCut.read p m (v.ordinalSub o p.trans n _ l)).mp b
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,e,c,by rwa [map_at e.arrow.1 g],m,n,v,o,d,l,k⟩
  rintro ⟨μ,η,I,K,F,E,W,q,C,Y,N,U,σ,X,a,b,c,h,m,n,v,o,d,l,k⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,deskArrow.read.mpr a,
    (deskCut.read a m (v.ordinalSub o a.trans n _ l)).mpr b,c,
    ⟨_,(b.arrow.1.2 _ c).2,h⟩,m,n,v,o,d,l,k⟩

theorem deskStep.forth :
    deskStep V V.omega A B T j ℓ V.empty V.omega w ↔
    widthStep V A B T j ℓ (fun t => V.mem t w) := by
  rw [deskStep.read]
  have u : V.omega ≠ V.empty := nonempty_set V.laws.infinity.1.1
  exact ⟨fun h => h.mapGuard (fun _ a => a u),fun h => h.mapGuard (fun _ a _ => a)⟩

end IU13B2.Dyadic.InternalTree.Loom
