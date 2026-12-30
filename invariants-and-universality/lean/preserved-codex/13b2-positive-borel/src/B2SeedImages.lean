import B2SeedLiteral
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

def tupleShape (V : ZFCModel.{0}) (X f n : V.obj) :=
  ∀ a, V.mem a X → V.mem a f → ∃ i, V.mem i X ∧ V.mem i n ∧ ∃ b, V.mem b X ∧ OrderedIn V X a i b

theorem tupleShape.form (V : ZFCModel.{0}) : Adm V (fun X s => tupleShape V X (s 0) (s 1)) := by
  have b := ordered_test V 3 4 5 (by decide) (by decide) (by decide)
  refine (((Emb.member V 3 0).imp (((Emb.member V 4 1).and (b.some 5)).some 4)).all 3).congr ?_
  intro X s
  simp (disch := decide) only [tupleShape,Function.update_self,Function.update_of_ne]

/-- Finite maps have exactly the transported coordinates. This also
    works when their original range bound is not a member of X. -/
theorem seed_images (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (a : V.mem f X) (wx : V.mem V.omega X) (nw : V.mem n V.omega) (p : V.Map f n ℓ) :
    ∀ z, V.mem z (V.app j f) ↔ ∃ i, V.mem i n ∧ z = V.ordered i (V.app j (V.app f i)) := by
  have nx := tx _ wx _ nw
  have fix := (actual_selected_omega_fixed e tx ty wx).2
  have s : tupleShape V X f n := by
    intro u b r
    obtain ⟨i,ii,rfl⟩ := p.1 _ r
    have h := Emb.edge_mem tx a (p.2 _ ii).2
    exact ⟨i,tx _ nx _ ii,ii,_,h,(ordered_in_iff tx b (tx _ nx _ ii) h).mpr rfl⟩
  have t : tupleShape V Y (V.app j f) (V.app j n) := (e.transfer3 (tupleShape.form V) a nx a).mp s
  rw [fix _ nw] at t
  intro z
  constructor
  · intro h
    have zy := ty _ (e.1.2 _ a).1 _ h
    obtain ⟨i,y,b,u,v,q⟩ := t _ zy h
    have eq := (ordered_in_iff ty zy y v).mp q
    subst z
    have g : V.atPair (V.app j f) (V.app j i) u := by
      rw [fix _ (V.omega_ord.1 _ nw _ b)]
      exact h
    have id := actual_aligned_unique_at e tx ty a (tx _ nx _ b) (Emb.edge_mem tx a (p.2 _ b).2)
      (fun _ d => (map_at p d).symm) _ v g
    exact ⟨i,b,by rw [id]⟩
  rintro ⟨i,b,rfl⟩
  have r := elementary_atPair_image e tx ty a (tx _ nx _ b)
    (Emb.edge_mem tx a (p.2 _ b).2) (p.2 _ b).2
  rw [fix _ (V.omega_ord.1 _ nw _ b)] at r
  exact r

theorem seed_congr (e : Elementary V X Y j) (e' : Elementary V X Z k)
    (tx : V.isTrans X) (ty : V.isTrans Y) (tz : V.isTrans Z)
    (a : V.mem f X) (wx : V.mem V.omega X) (nw : V.mem n V.omega) (p : V.Map f n ℓ)
    (eq : ∀ i, V.mem i ℓ → V.app j i = V.app k i) : V.app j f = V.app k f := by
  apply V.laws.ext
  intro z
  rw [seed_images e tx ty a wx nw p,seed_images e' tx tz a wx nw p]
  exact exists_congr fun i => and_congr_right fun b => by rw [eq _ (p.2 _ b).1]

end IU13B2.Dyadic.InternalTree.Loom
