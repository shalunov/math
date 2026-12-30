import B2ExtendTestCount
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


theorem testContext.numbers (c : testContext V m X Y U W H)
    (l : V.mem i m) (r : V.mem j m) (ne : i ≠ j) (x : V.sub V.omega X) (y : V.sub V.omega Y)
    (a : slotCount V U W H i V.empty) (b : slotCount V U W H j V.empty)
    (f : slotSucc V U W H i j) (g : slotSucc V U W H j i) :
    ∀ n, V.mem n V.omega → slotCount V U W H i n ∧ slotCount V U W H j n := by
  refine V.induct (push U (push W (push H (push i (V.env j)))))
    (fun s => slotCount V (s 1) (s 2) (s 3) (s 4) (s 0) ∧
      slotCount V (s 1) (s 2) (s 3) (s 5) (s 0))
    (by unfold slotCount rowAssertion; int16410) ⟨a,b⟩ ?_
  rintro n e ⟨p,q⟩
  exact ⟨c.countStep l r ne (x _ e) (y _ e) q f,c.countStep r l ne.symm (x _ e) (y _ e) p g⟩

theorem testContext.zero (c : testContext V m X Y U W H)
    (l : V.mem i m) (r : V.mem j m) (ne : i ≠ j) (x : V.isTrans X) (y : V.isTrans Y) :
    slotCount V U W H i V.empty := by
  have v {Z u} (s : V.Map u m Z) (t : V.isTrans Z) :
      (¬ ∃ w, testAt V false (V.app w j) (V.app w i) ∧
        IU13B1.Large.column V m Z u w j) ↔ V.atPair u i V.empty := by
    constructor
    · intro h
      have e : V.app u i = V.empty := by
        refine V.laws.ext _ _ fun z => ⟨fun a => ?_,fun a => (V.laws.empty_spec _ a).elim⟩
        obtain ⟨w,p,q,e⟩ := Emb.change_at (a:=j) s (t _ (s.2 _ l).1 _ a)
        apply False.elim
        apply h
        refine ⟨w,?_,s,p,q⟩
        rw [e r,← q _ l ne]
        exact a
      rw [← e]
      exact (s.2 _ l).2
    rintro b ⟨w,k,_,_,q⟩
    rw [← q _ l ne,map_at s b] at k
    exact V.laws.empty_spec _ k
  exact (c.neg (c.existsCol r (c.atomic r l false))).congr
    (fun _ z => v ((c.left _).mp z) x) (fun _ z => v ((c.right _).mp z) y)

end IU13B2.Dyadic.InternalTree.Loom
