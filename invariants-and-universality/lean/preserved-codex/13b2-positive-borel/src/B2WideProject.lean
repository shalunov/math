import B2WideTuples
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


theorem chartOn.wideAtom (p : chartOn V f X π) (h : wideChart V P A T f κ)
    (c : codes V n (V.app f X) U) (d : codes V n X B)
    (nw : V.mem n V.omega) (ba : V.mem B A) (z : V.mem i n) (w : V.mem j n)
    {b₁ : Prop} (r : IU13B1.Large.atom V U D i j b₁) (t : IU13B1.Large.atom V B E i j b₁) :
    chartAgrees V A U B π D E := by
  refine ⟨fun x m => ((r _).mp m).1,fun x m => ((t _).mp m).1,
    h.rules.2.2.2.1 _ _ _ _ ba (h.nats _ (V.omega_ord.1 _ nw _ z))
      (h.nats _ (V.omega_ord.1 _ nw _ w)) _ (chartAtom.read d z w t),?_⟩
  intro a b s l g
  have q := (c _).mp s
  have v := (d _).mp l
  have eq : V.app a i = V.app a j ↔ V.app π (V.app a i) = V.app π (V.app a j) :=
    ⟨congrArg _,p.wideInj h _ _ (q.2 _ z).1 (q.2 _ w).1⟩
  rw [r,t,seed_pull_function_read q p.1 v g z,seed_pull_function_read q p.1 v g w,
    eq,p.wideMem h (q.2 _ z).1 (q.2 _ w).1]
  simp only [s,l,true_and]


theorem chartOn.wideProject (p : chartOn V f X π) (h : wideChart V P A T f κ)
    (c : codes V n (V.app f X) U) (d : codes V n X B)
    (nw : V.mem n V.omega) (xa : V.mem X A) (ba : V.mem B A)
    (w : V.mem i n) (l : chartAgrees V A U B π D E)
    (r : IU13B1.Large.project V n (V.app f X) D i R)
    (t : IU13B1.Large.project V n X E i Y) :
    chartAgrees V A U B π R Y := by
  have na := h.nats _ nw
  have ia := h.nats _ (V.omega_ord.1 _ nw _ w)
  have sub s (m : V.mem s R) : V.mem s U := by
    obtain ⟨a,_,u⟩ := (r _).mp m
    exact (c _).mpr u.1
  have g := chartProject.read d l.2.1 t
  refine ⟨sub,fun x m => ((g x).mp m).1,
    h.rules.2.2.2.2.2.2.1 _ _ _ _ _ ba l.2.2.1 na ia g,?_⟩
  intro a b am bm j₁
  have a₁ := (c _).mp am
  have b₁ := (d _).mp bm
  have eq k (kn : V.mem k n) := seed_pull_function_read a₁ p.1 b₁ j₁ kn
  constructor
  · intro m
    obtain ⟨u,ud,col⟩ := (r _).mp m
    obtain ⟨v,q,u₁⟩ := actual_seed_pull_function col.2.1 p.1
    have ve := (l.2.2.2 _ _ (l.1 _ ud) ((d _).mpr q) u₁).mp ud
    exact (t _).mpr ⟨v,ve,(p.wideColumn h a₁ b₁ eq col.2.1 q
      (fun _ k => seed_pull_function_read col.2.1 p.1 q u₁ k)).mp col⟩
  intro m
  obtain ⟨v,va,ve,k⟩ := h.rules.2.2.2.2.2.2.2 _ _ _ _ l.2.2.1 na
    (p.wideHullTuple h nw a₁ b₁ eq) ia ((g _).mp m).2
  have v₁ := (d _).mp (l.2.1 _ ve)
  obtain ⟨u,u₁,u₂⟩ := p.wideLower h xa nw v₁ va
  have ud := (chartAgrees.eval p c d l ((c _).mpr u₁) (l.2.1 _ ve) u₂).mpr ve
  exact (r _).mpr ⟨u,ud,(p.wideColumn h a₁ b₁ eq u₁ v₁ u₂).mpr
    ((chartColumn.iff b₁ v₁).mp k)⟩




end IU13B2.Dyadic.InternalTree.Loom
