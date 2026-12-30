import B2RivalTest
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

def rowParams (G : SharpEMDecoder V) (ν W N z : V.obj) :=
  V.atPair z (sharpTag V 0) V.omega ∧
  V.atPair z (sharpTag V 1) V.empty ∧
  V.atPair z (sharpTag V 2) G.C ∧
  V.atPair z (sharpTag V 3) G.EL ∧
  V.atPair z (sharpTag V 4) G.ER ∧
  V.atPair z (sharpTag V 5) G.ML ∧
  V.atPair z (sharpTag V 6) G.MR ∧
  V.atPair z (sharpTag V 7) G.Fl ∧
  V.atPair z (sharpTag V 8) G.Fr ∧
  V.atPair z (sharpTag V 9) G.Bdy ∧
  V.atPair z (sharpTag V 10) ν ∧
  V.atPair z (sharpTag V 11) W ∧
  V.atPair z (sharpTag V 12) N

theorem rowParams.make
    (p0 : V.mem V.omega U)
    (p1 : V.mem V.empty U)
    (p2 : V.mem G.C U)
    (p3 : V.mem G.EL U)
    (p4 : V.mem G.ER U)
    (p5 : V.mem G.ML U)
    (p6 : V.mem G.MR U)
    (p7 : V.mem G.Fl U)
    (p8 : V.mem G.Fr U)
    (p9 : V.mem G.Bdy U)
    (p10 : V.mem ν U)
    (p11 : V.mem W U)
    (p12 : V.mem N U) :
    ∃ z, V.Map z V.omega U ∧ rowParams G ν W N z := by
  obtain ⟨a13,m13,_⟩ := constant_assignment p12
  obtain ⟨a12,m12,h12⟩ := sharp_assignment_push_exists p12 m13
  obtain ⟨a11,m11,h11⟩ := sharp_assignment_push_exists p11 m12
  obtain ⟨a10,m10,h10⟩ := sharp_assignment_push_exists p10 m11
  obtain ⟨a9,m9,h9⟩ := sharp_assignment_push_exists p9 m10
  obtain ⟨a8,m8,h8⟩ := sharp_assignment_push_exists p8 m9
  obtain ⟨a7,m7,h7⟩ := sharp_assignment_push_exists p7 m8
  obtain ⟨a6,m6,h6⟩ := sharp_assignment_push_exists p6 m7
  obtain ⟨a5,m5,h5⟩ := sharp_assignment_push_exists p5 m6
  obtain ⟨a4,m4,h4⟩ := sharp_assignment_push_exists p4 m5
  obtain ⟨a3,m3,h3⟩ := sharp_assignment_push_exists p3 m4
  obtain ⟨a2,m2,h2⟩ := sharp_assignment_push_exists p2 m3
  obtain ⟨a1,m1,h1⟩ := sharp_assignment_push_exists p1 m2
  obtain ⟨a0,m0,h0⟩ := sharp_assignment_push_exists p0 m1
  have z0 : V.atPair a0 (sharpTag V 0) V.omega := by rw [sharpTag]; exact h0.1
  have z1 : V.atPair a1 (sharpTag V 0) V.empty := by rw [sharpTag]; exact h1.1
  have z2 : V.atPair a2 (sharpTag V 0) G.C := by rw [sharpTag]; exact h2.1
  have z3 : V.atPair a3 (sharpTag V 0) G.EL := by rw [sharpTag]; exact h3.1
  have z4 : V.atPair a4 (sharpTag V 0) G.ER := by rw [sharpTag]; exact h4.1
  have z5 : V.atPair a5 (sharpTag V 0) G.ML := by rw [sharpTag]; exact h5.1
  have z6 : V.atPair a6 (sharpTag V 0) G.MR := by rw [sharpTag]; exact h6.1
  have z7 : V.atPair a7 (sharpTag V 0) G.Fl := by rw [sharpTag]; exact h7.1
  have z8 : V.atPair a8 (sharpTag V 0) G.Fr := by rw [sharpTag]; exact h8.1
  have z9 : V.atPair a9 (sharpTag V 0) G.Bdy := by rw [sharpTag]; exact h9.1
  have z10 : V.atPair a10 (sharpTag V 0) ν := by rw [sharpTag]; exact h10.1
  have z11 : V.atPair a11 (sharpTag V 0) W := by rw [sharpTag]; exact h11.1
  have z12 : V.atPair a12 (sharpTag V 0) N := by rw [sharpTag]; exact h12.1
  exact ⟨a0,m0,z0,
    playSlot.shift h0 (z1),
    playSlot.shift h0 (playSlot.shift h1 (z2)),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (z3))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (z4)))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (playSlot.shift h4 (z5))))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (playSlot.shift h4 (playSlot.shift h5 (z6)))))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (playSlot.shift h4 (playSlot.shift h5 (playSlot.shift h6 (z7))))))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (playSlot.shift h4 (playSlot.shift h5 (playSlot.shift h6 (playSlot.shift h7 (z8)))))))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (playSlot.shift h4 (playSlot.shift h5 (playSlot.shift h6 (playSlot.shift h7 (playSlot.shift h8 (z9))))))))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (playSlot.shift h4 (playSlot.shift h5 (playSlot.shift h6 (playSlot.shift h7 (playSlot.shift h8 (playSlot.shift h9 (z10)))))))))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (playSlot.shift h4 (playSlot.shift h5 (playSlot.shift h6 (playSlot.shift h7 (playSlot.shift h8 (playSlot.shift h9 (playSlot.shift h10 (z11))))))))))),
    playSlot.shift h0 (playSlot.shift h1 (playSlot.shift h2 (playSlot.shift h3 (playSlot.shift h4 (playSlot.shift h5 (playSlot.shift h6 (playSlot.shift h7 (playSlot.shift h8 (playSlot.shift h9 (playSlot.shift h10 (playSlot.shift h11 (z12))))))))))))⟩


end IU13B2.Dyadic.InternalTree.Loom
