import B2OwnInspectEnvironment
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


theorem inspection.position (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t)
    (d : V.mem i κ) (e : V.mem j κ) (u : V.mem x Y) (v : V.mem y Y)
    (f : wordSupport V κ W) :
    ∃ D R a b, sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R ∧ V.mem i D ∧ V.mem j D ∧
      V.sub W D ∧ atSample V U Z F D R π a x ∧ atSample V U Z F D R π b y := by
  obtain ⟨p,k,rfl⟩ := r.onto _ (r.slice.1 _ u)
  obtain ⟨q,l,rfl⟩ := r.onto _ (r.slice.1 _ v)
  obtain ⟨_,_,_,g⟩ := r.towordSystem.joint r.ord k l
  have b := r.letters
  obtain ⟨_,_,_,h⟩ := r.towordSystem.joint r.ord (b.map.2 _ d).1 (b.map.2 _ e).1
  obtain ⟨_,s,z,w,_⟩ := g.finite.merge h.finite
  obtain ⟨D,t,a,c,_⟩ := s.merge f
  obtain ⟨_,o⟩ := r.block
  obtain ⟨R,P⟩ := o.place r.ord t.1 t.count
  obtain ⟨_,x'⟩ := r.towordSystem.sample P k ((((r.towordSystem.cover k).mpr g.left).larger z).larger a)
  obtain ⟨_,y'⟩ := r.towordSystem.sample P l ((((r.towordSystem.cover l).mpr g.right).larger z).larger a)
  exact ⟨D,R,_,_,⟨r,P⟩,a _ (w _ ((b.cover i d _).mp ((r.towordSystem.cover (b.map.2 _ d).1).mpr h.left))),
    a _ (w _ ((b.cover j e _).mp ((r.towordSystem.cover (b.map.2 _ e).1).mpr h.right))),c,⟨_,x',rfl⟩,⟨_,y',rfl⟩⟩

theorem risingTuple.support (n₀ : V.mem n V.omega) (p : risingTuple V n κ z) :
    ∃ W, wordSupport V κ W ∧ ∀ i, V.mem i n → V.mem (V.app z i) W := by
  obtain ⟨W,w,m,h⟩ := coloredRange p.1
  have inj : V.InjOn z n := by
    intro i j a b e
    rcases (ord_mem V.omega_ord n₀).2.2 _ _ a b with l|l|l
    · exact l
    · exact (no_self_at _ (e ▸ p.2 i j a b l : V.mem (V.app z j) (V.app z j))).elim
    exact (no_self_at _ (e ▸ p.2 j i b a l : V.mem (V.app z j) (V.app z j))).elim
  obtain ⟨g,d,f,t,_⟩ := V.inverse m inj h
  exact ⟨_,⟨w,_,n₀,g,d,f,t⟩,fun _ i => (m.2 _ i).1⟩

end IU13B2.Dyadic.InternalTree.Loom
