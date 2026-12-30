import B2FoldTruthLeast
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


theorem foldLeast.closed (r : foldLeast V n A B U W H) (s : codes V n A U) (t : codes V n B W)
    (k : innerRules V X) (tx : V.isTrans X) (m : V.mem n X)
    (subset : ∀ a, V.mem a X → ∀ b, V.sub b a → V.mem b X) (u : V.mem U X) (w : V.mem W X) : foldClosed V n U W H := by
  have atom' (b : Bool) : foldAtom V b n U W H := by
    intro i a j c
    obtain ⟨D,_,x⟩ := k.atomic b _ u _ (tx _ m _ a) _ (tx _ m _ c) _ u
    obtain ⟨E,_,y⟩ := k.atomic b _ w _ (tx _ m _ a) _ (tx _ m _ c) _ w
    refine ⟨D,E,(r _ _).mpr ⟨x.1,y.1,?_⟩,x,y⟩
    intro L p
    apply p.atoms i j a c
    have e := x.asAtom s a c
    have f := y.asAtom t a c
    cases b
    · exact .inr ⟨by simpa using e,by simpa using f⟩
    exact .inl ⟨by simpa using e,by simpa using f⟩
  have lift {D E} (z : V.atPair H D E) : V.mem D X ∧ V.mem E X := by
    obtain ⟨d,e,_⟩ := (r _ _).mp z
    exact ⟨subset _ u _ d,subset _ w _ e⟩
  refine ⟨atom' true,atom' false,fun _ _ e => ⟨((r _ _).mp e).1,((r _ _).mp e).2.1⟩,?_,?_,?_⟩
  · intro D E z
    obtain ⟨P,_,x⟩ := k.neg _ u _ (lift z).1 _ u _ u
    obtain ⟨Q,_,y⟩ := k.neg _ w _ (lift z).2 _ w _ w
    exact ⟨P,Q,(r _ _).mpr ⟨x.1,y.1,fun _ v =>
      v.neg _ _ (((r _ _).mp z).2.2 _ v) _ _ x.total y.total⟩,x,y⟩
  · intro D E z P Q p
    obtain ⟨L,_,x⟩ := k.conj _ (lift z).1 _ (lift p).1 _ (lift z).1 _ (lift z).1
    obtain ⟨R,_,y⟩ := k.conj _ (lift z).2 _ (lift p).2 _ (lift z).2 _ (lift z).2
    obtain ⟨d,e,o⟩ := (r _ _).mp z
    exact ⟨L,R,(r _ _).mpr ⟨fun _ g => d _ (x.1 _ g),fun _ g => e _ (y.1 _ g),fun _ v =>
      v.conj _ _ _ _ (o _ v) (((r _ _).mp p).2.2 _ v) _ _ x.total y.total⟩,x,y⟩
  intro i a D E z
  obtain ⟨P,_,x⟩ := k.proj _ u _ (lift z).1 _ m _ (tx _ m _ a)
  obtain ⟨Q,_,y⟩ := k.proj _ w _ (lift z).2 _ m _ (tx _ m _ a)
  obtain ⟨d,e,o⟩ := (r _ _).mp z
  exact ⟨P,Q,(r _ _).mpr ⟨x.1,y.1,fun _ v =>
    v.some _ a _ _ (o _ v) _ _ (x.asProj s d) (y.asProj t e)⟩,x,y⟩

end IU13B2.Dyadic.InternalTree.Loom
