import B2OwnShiftMake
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



theorem offsetBits.lift (ι : Inclusion V N₀) :
    offsetBits N₀ (ι.j x) (ι.j n) (ι.j y) ↔ offsetBits V x n y := by
  simp only [offsetBits,exists_eq_left]
  constructor
  · intro p i
    simpa only [←ι.succ,ι.mem] using p (ι.j i)
  intro p i
  constructor
  · intro h
    obtain ⟨j,v,rfl⟩ := (ι.members _ _).mp h
    rw [←ι.succ,ι.mem,ι.mem]
    exact (p j).mp v
  rintro ⟨u,v⟩
  obtain ⟨j,h,rfl⟩ := (ι.members _ _).mp u
  rw [←ι.succ,ι.mem] at v
  exact (ι.mem _ _).mpr ((p _).mpr ⟨h,v⟩)

theorem boardNode.lift (ι : Inclusion V N₀) :
    N₀.mem (boardNode N₀ (ι.j n) (ι.j x) (ι.j y) (ι.j f)) (ι.j X) ↔
    V.mem (boardNode V n x y f) X := by
  simp only [boardNode,←ι.ordered,ι.mem]

theorem oneLater.lift (ι : Inclusion V N₀) (h : V.mem n V.omega) :
    oneLater N₀ N₀.empty (ι.j ξ) (ι.j X) (ι.j n) (ι.j a) (ι.j b) (ι.j f) ↔
    oneLater V V.empty ξ X n a b f := by
  constructor
  · rintro (e|⟨k,u,v,g,s,t,l,r,m,q,o⟩)
    · exact .inl (ι.inj _ _ (e.trans ι.zero.symm))
    obtain ⟨k,w,rfl⟩ := (ι.members _ _).mp s
    have i := V.omega_ord.1 _ h _ w
    obtain ⟨u,_,rfl⟩ := old_word ι i (fun j z => ((l j).mp z).1)
    obtain ⟨v,_,rfl⟩ := old_word ι i (fun j z => ((r j).mp z).1)
    obtain ⟨g,a',rfl⟩ := rank_old_map ι i m
    exact .inr ⟨_,_,_,_,w,ι.inj _ _ (t.trans (ι.succ _).symm),
      (boardInclusion.bits ι).mp l,(offsetBits.lift ι).mp r,a',(rank_subset ι).mp q,
      (boardNode.lift ι).mp o⟩
  rintro (e|⟨k,u,v,g,s,t,l,r,m,q,o⟩)
  · exact .inl ((congrArg ι.j e).trans ι.zero)
  exact .inr ⟨_,_,_,_,(ι.mem _ _).mpr s,(congrArg ι.j t).trans (ι.succ _),
    (boardInclusion.bits ι).mpr l,(offsetBits.lift ι).mpr r,lift_map ι m,(rank_subset ι).mpr q,
    (boardNode.lift ι).mpr o⟩

end IU13B2.Dyadic.InternalTree.Loom
