import IU13BPriorReplayCut

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable {N₀ N₁ : ZFCModel.{0}} {e : Inclusion V N₀} {I₀ : N₀.obj} 

theorem observe (v : Visible e I₀ G) (m : V.Map f A U) :
    ∃ Y, Visible e Y (Collected V A f G) := by
  obtain ⟨Y,r⟩ := N₀.cut (e.j U) (push I₀ (push (e.j A) (N₀.env (e.j f))))
    (fun s => ∃ p, N₀.mem p (s 1) ∧ N₀.mem p (s 2) ∧ N₀.atPair (s 3) p (s 0)) (by int16410)
  refine ⟨Y,?_⟩
  intro y
  rw [r]
  constructor
  · rintro ⟨k,p,l,b,a⟩
    obtain ⟨q,t,rfl⟩ := (v _).mp l
    obtain ⟨x,_,rfl⟩ := (e.members _ _).mp k
    exact ⟨x,⟨q,t,(e.mem _ _).mp b,map_at m ((e.graph _ _ _).mp a)⟩,rfl⟩
  rintro ⟨_,⟨p,l,t,rfl⟩,rfl⟩
  exact ⟨(e.mem _ _).mpr (m.2 _ t).1,_,(see v _).mpr l,(e.mem _ _).mpr t,
    (e.graph _ _ _).mpr (m.2 _ t).2⟩

theorem carry_start [Countable V.obj] [Countable N₀.obj]
    (s₀ : Cross.Stage V P L T D Q R V.empty)
    (nz : V.mem V.empty k) (hk : V.mem k V.omegaTwo) (hi : Cut V P k J)
    (g : Generic (internalOrder (cut_order s₀.it.orderOn hi)) G)
    (vis : Visible e I₀ Z) (st : Starts V Q R G Z) (pg : p ∈ G) :
    ∃ (N₁ : ZFCModel.{0}) (j : Inclusion N₀ N₁) (F : Set V.obj) (I₁ : N₁.obj),
      Countable N₁.obj ∧ Generic (internalOrder (cut_order s₀.it.orderOn hi)) F ∧ p ∈ F ∧
      Starts V Q R F Z ∧ Visible (compose e j) I₁ F := by
  have inc : V.sub (V.succ V.empty) k := by
    intro x m
    rcases (V.mem_succ _ _).mp m with j|rfl
    · exact (V.laws.empty_spec _ j).elim
    exact nz
  obtain ⟨_,v⟩ := starts_visible vis st
  obtain ⟨N₁,j,F,I₁,c,y,q,eq,b⟩ := carry_cut s₀.it (next_coord s₀.here) inc hk s₀.right hi g v pg
  refine ⟨N₁,j,F,I₁,c,y,q,?_,b⟩
  intro r m
  rw [←st r m]
  have h : r ∈ segment V G R ↔ r ∈ segment V F R := by rw [eq]
  exact ⟨fun u => (h.mpr ⟨u,m⟩).1,fun u => (h.mp ⟨u,m⟩).1⟩

end IU13B1.Prior
