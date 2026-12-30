import B2InsideOperations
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


theorem innerRelation (V : ZFCModel.{0}) (U B X j : V.obj) :
    ∃ H, ∀ D E, V.atPair H D E ↔ V.sub D U ∧ V.sub E B ∧ V.mem D X ∧ V.atPair j D E := by
  obtain ⟨H,t⟩ := V.relate (V.power U) (V.power B) (push X (V.env j))
    (fun s => V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) (by sets16410)
  change V.Rel (V.power U) (V.power B) H (fun D E => V.mem D X ∧ V.atPair j D E) at t
  refine ⟨H,?_⟩
  intro D E
  constructor
  · intro p
    obtain ⟨x,y,u,v,w⟩ := t.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) w
    exact ⟨(V.laws.power_spec _ _).mp u,(V.laws.power_spec _ _).mp v,(t.2 _ _ u v).mp p⟩
  rintro ⟨u,v,h⟩
  exact (t.2 _ _ ((V.laws.power_spec _ _).mpr u) ((V.laws.power_spec _ _).mpr v)).mpr h

theorem innerEmbedding.algebra (e : innerEmbedding V X Y j) (a : innerRules V X)
    (u : V.mem U X) (c : codes V n A U) (d : codes V n (V.app j A) (V.app j U))
    (w : V.mem n X) (p : V.sub n X) (f : ∀ i, V.mem i n → V.app j i = i) (eq : V.app j n = n)
    (r : ∀ D E, V.atPair H D E ↔ V.sub D U ∧ V.sub E (V.app j U) ∧ V.mem D X ∧ V.atPair j D E) :
    Closed V n A (V.app j A) U (V.app j U) H := by
  have out {D E} (s : V.sub D U) (t : V.sub E (V.app j U)) (l : V.mem D X ∧ E = V.app j D) :
      V.atPair H D E := (r _ _).mpr ⟨s,t,l.1,by rw [l.2]; exact (e.map.2 _ l.1).2⟩
  constructor
  · intro i k iw kw D E z
    have atom' (b : Bool) (x : atom V U D i k (b = true))
        (y : atom V (V.app j U) E i k (b = true)) : V.atPair H D E := by
      have m := innerAtom.cut c iw kw x
      have l := innerAtom.cut d iw kw y
      exact out m.1 l.1 ((a.atomic b).carry (innerAtom.ticket V b) e u (p _ iw)
        (p _ kw) u m (by rw [f _ iw,f _ kw]; exact l))
    rcases z with ⟨x,y⟩|⟨x,y⟩
    · exact atom' true (by simpa using x) (by simpa using y)
    exact atom' false (by simpa using x) (by simpa using y)
  · intro D E h P Q x y
    obtain ⟨_,_,g,l⟩ := (r _ _).mp h
    rw [← map_at e.map l] at y
    exact out (innerMinus.cut x).1 (innerMinus.cut y).1
      (a.neg.carry (innerMinus.ticket V) e u g u u (innerMinus.cut x) (innerMinus.cut y))
  · intro D E P Q h k L R x y
    obtain ⟨s,t,g,l⟩ := (r _ _).mp h
    obtain ⟨_,_,b,o⟩ := (r _ _).mp k
    have z := innerAnd.cut y
    have v : V.sub R (V.app j U) := fun _ m => t _ (z.1 _ m)
    rw [← map_at e.map l,← map_at e.map o] at y
    exact out (fun _ m => s _ ((x _).mp m).1) v
      (a.conj.carry (innerAnd.ticket V) e g b g g (innerAnd.cut x) (innerAnd.cut y))
  intro i l D E h P Q x y
  obtain ⟨s,t,g,k⟩ := (r _ _).mp h
  have v := innerProj.cut d t y
  have z := innerProj.cut c s x
  rw [← map_at e.map k] at v
  exact out z.1 v.1 (a.proj.carry (innerProj.ticket V) e u g w (p _ l) z
    (by rw [eq,f _ l]; exact v))

end IU13B2.Dyadic.InternalTree.Loom
