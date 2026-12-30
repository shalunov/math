import B2OwnAlgebraHead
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


theorem oneSlot {i : V.obj} (a : V.mem i (V.succ V.empty)) : i = V.empty :=
  ((V.mem_succ _ _).mp a).resolve_left (V.laws.empty_spec _)

theorem oneSlot.rising (a : V.Map z (V.succ V.empty) X) :
    risingTuple V (V.succ V.empty) X z := by
  refine ⟨a,?_⟩
  intro i j _ b d
  rw [oneSlot b] at d
  exact (V.laws.empty_spec _ d).elim

theorem oneSlot.exists_row (u : V.mem i κ) :
    ∃ z, risingTuple V (V.succ V.empty) κ z ∧ V.atPair z V.empty i := by
  obtain ⟨_,q⟩ := V.relate (V.succ V.empty) κ (V.env i)
    (fun s => s 1 = s 2) (by sets16410)
  obtain ⟨z,l,d⟩ := select q (fun _ _ => ⟨i,u,rfl⟩)
  have e : V.app z V.empty = i := d _ (at_top _ _)
  exact ⟨z,rising l,e ▸ (l.2 _ (at_top _ _)).2⟩

def namedLetter (V : ZFCModel.{0}) (κ o u N Z F f i x : V.obj) :=
  ∃ z, V.Map z u κ ∧ V.atPair z o i ∧ V.atPair N x u ∧ V.atPair Z x z ∧ V.atPair F x f

theorem wordStretch.letters (r : wordStretch V κ J W U N Z F A T π)
    (u : V.mem f A) (m : wordOperation V κ W (V.succ V.empty) f) :
    ∃ L, V.Map L κ U ∧ ∀ i, V.mem i κ →
      namedLetter V κ V.empty (V.succ V.empty) N Z F f i (V.app L i) := by
  obtain ⟨_,q⟩ := V.relate κ U
    (push κ (push V.empty (push (V.succ V.empty) (push N (push Z (push F (V.env f)))))))
    (fun s => namedLetter V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by unfold namedLetter; sets16410)
  change V.Rel κ U _ (namedLetter V κ V.empty (V.succ V.empty) N Z F f) at q
  apply select q
  intro i a
  obtain ⟨z,t,b⟩ := oneSlot.exists_row a
  obtain ⟨x,k,e,d,l⟩ := r.code _ _ _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1) t u m
  obtain ⟨_,s⟩ := r.supports
  obtain ⟨_,g⟩ := r.symbols
  exact ⟨x,k,z,t.1,b,e ▸ (r.widths.2 _ k).2,d ▸ (s.2 _ k).2,l ▸ (g.2 _ k).2⟩

end IU13B2.Dyadic.InternalTree.Loom
