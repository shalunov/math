import B2OwnPackingWitness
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


theorem wordStretch.stays (r : wordStretch V κ J W U N Z F A T π)
    (q : actsOnWords V κ W A R) (d : wordRetract V B R)
    (p : blockPlacement V X J H) (u : wordSample V U Z F X H x a)
    (p' : blockPlacement V Y J H') (u' : wordSample V U Z F Y H' x b)
    (l : V.mem a B) : V.mem b B := by
  obtain ⟨z,w,h,k⟩ := r.towordBook.operator q u.code u.code
  obtain ⟨c,t⟩ := r.towordSystem.sample p w (h _ u.cover u.cover)
  obtain ⟨c',t'⟩ := r.towordSystem.sample p' w (h _ u'.cover u'.cover)
  have g := (d _ _ (k _ _ _ _ _ p u u t)).2 l
  have i := (r.equal _ _ _ _ _ _ p t u).mpr g
  have e := (r.equal _ _ _ _ _ _ p' t' u').mp i
  exact e ▸ (d _ _ (k _ _ _ _ _ p' u' u' t')).1

def wordSlice (V : ZFCModel.{0}) (J U Z F T π B C : V.obj) :=
  V.sub C T ∧ ∀ X H x a, blockPlacement V X J H → wordSample V U Z F X H x a →
    (V.mem (V.app π x) C ↔ V.mem a B)

theorem wordStretch.slice (r : wordStretch V κ J W U N Z F A T π)
    (q : actsOnWords V κ W A R) (d : wordRetract V B R) :
    ∃ C, wordSlice V J U Z F T π B C := by
  obtain ⟨C,e⟩ := V.cut T (push U (push π (push J (push Z (push F (V.env B))))))
    (fun s => ∃ y Y K b, V.mem y (s 1) ∧ V.atPair (s 2) y (s 0) ∧
      wordOrdered V Y (s 3) K ∧ wordCovered V (s 4) y Y ∧ wordRead V (s 4) (s 5) K y b ∧
      V.mem b (s 6)) (by unfold wordOrdered wordCovered wordRead shortComposite; sets16410)
  refine ⟨C,fun x m => ((e x).mp m).1,?_⟩
  intro X H x a p u
  rw [e]
  constructor
  · rintro ⟨_,y,Y,K,b,w,f,t,k,j,l⟩
    have g : wordSample V U Z F Y K y b := ⟨w,k,j⟩
    obtain ⟨_,h⟩ := r.block
    obtain ⟨_,_,_,_,_,i,a₁,a₂,_⟩ := r.towordSystem.triple r.ord h w u.code u.code
    have z := r.stays q d (wordOrdered.iff.mp t) g i a₁ l
    have s := (r.equal _ _ _ _ _ _ i a₁ a₂).mp (map_at r.map f)
    rw [s] at z
    exact r.stays q d i a₂ p u z
  intro l
  obtain ⟨v,w⟩ := r.map.2 _ u.code
  exact ⟨v,x,X,H,a,u.code,w,wordOrdered.iff.mpr p,u.cover,u.read,l⟩

end IU13B2.Dyadic.InternalTree.Loom
