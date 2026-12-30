import B2ChartAssignments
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


def chartAgrees (V : ZFCModel.{0}) (A U B π D E : V.obj) :=
  V.sub D U ∧ V.sub E B ∧ V.mem E A ∧ ∀ s t, V.mem s U → V.mem t B →
    SeedPullFunc V s π t → (V.mem s D ↔ V.mem t E)

theorem chartRelation (V : ZFCModel.{0}) (A U B π : V.obj) :
    ∃ H, ∀ D E, V.atPair H D E ↔ chartAgrees V A U B π D E := by
  obtain ⟨H,h⟩ := V.relate (V.power U) (V.power B) (push A (push U (push B (V.env π))))
    (fun s => chartAgrees V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold chartAgrees SeedPullFunc; sets16410)
  change V.Rel (V.power U) (V.power B) H (chartAgrees V A U B π) at h
  refine ⟨H,?_⟩
  intro D E
  constructor
  · intro m
    obtain ⟨x,y,mx,my,t⟩ := h.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    exact (h.2 _ _ mx my).mp m
  intro p
  exact (h.2 _ _ ((V.laws.power_spec _ _).mpr p.1)
    ((V.laws.power_spec _ _).mpr p.2.1)).mpr p

theorem chartAgrees.eval (p : chartOn V f X π)
    (c : codes V n (V.app f X) U) (d : codes V n X B) (l : chartAgrees V A U B π D E)
    (s : V.mem a U) (t : V.mem b B)
    (m : ∀ i, V.mem i n → V.app b i = V.app π (V.app a i)) : V.mem a D ↔ V.mem b E := by
  have v := (c _).mp s
  obtain ⟨y,g,q⟩ := actual_seed_pull_function v p.1
  have eq : b = y := V.map_ext ((d _).mp t) g
    (fun i z => (m _ z).trans (seed_pull_function_read v p.1 g q z).symm)
  exact l.2.2.2 _ _ s t (eq.symm ▸ q)

theorem chartOn.atom (p : chartOn V f X π) (h : chartHull V P A T f)
    (c : codes V n (V.app f X) U) (d : codes V n X B)
    (nw : V.mem n V.omega) (ba : V.mem B A) (z : V.mem i n) (w : V.mem j n)
    {b₁ : Prop} (r : atom V U D i j b₁) (t : atom V B E i j b₁) :
    chartAgrees V A U B π D E := by
  refine ⟨fun x m => ((r _).mp m).1,fun x m => ((t _).mp m).1,
    h.rules.2.2.2.1 _ _ _ _ ba (h.nats _ (V.omega_ord.1 _ nw _ z))
      (h.nats _ (V.omega_ord.1 _ nw _ w)) _ (chartAtom.read d z w t),?_⟩
  intro a b s l g
  have q := (c _).mp s
  have v := (d _).mp l
  have eq : V.app a i = V.app a j ↔ V.app π (V.app a i) = V.app π (V.app a j) :=
    ⟨congrArg _,p.inj h _ _ (q.2 _ z).1 (q.2 _ w).1⟩
  rw [r,t,seed_pull_function_read q p.1 v g z,seed_pull_function_read q p.1 v g w,
    eq,p.mem h (q.2 _ z).1 (q.2 _ w).1]
  simp only [s,l,true_and]


end IU13B2.Dyadic.InternalTree.Loom
