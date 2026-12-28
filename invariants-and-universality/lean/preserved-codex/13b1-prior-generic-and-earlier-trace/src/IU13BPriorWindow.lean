import IU13BPriorCorridor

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

theorem see (v : Visible e I₀ G) (x : V.obj) : N₀.mem (e.j x) I₀ ↔ x ∈ G :=
  (v _).trans ⟨fun ⟨_,m,q⟩ => e.inj _ _ q ▸ m,fun h => ⟨_,h,rfl⟩⟩

theorem starts_visible (v : Visible e I₀ Z) (k : Starts V Q R G Z) :
    ∃ J, Visible e J (segment V G R) := by
  obtain ⟨B,tr,i⟩ := ground_transitive_cover V R
  obtain ⟨_,b,d⟩ := Fragment.Read.evaluate tr Q
  have h {p u} (l : V.mem p R) (t : V.atPair p V.empty u) :
      V.atPair b u (interpret V Q u) := by
    have j := (Fragment.components tr (tr _ (tr _ i _ l) _ t)).2
    rw [interpret,←(interprets _ _ _).choose_spec _ _ _ d j]
    exact (d.map.2 _ j).2
  obtain ⟨J,z⟩ := N₀.cut (e.j R) (push (e.j V.empty) (push (e.j b) (N₀.env I₀)))
    (fun t => ∀ x y, N₀.atPair (t 0) (t 1) x → N₀.atPair (t 2) x y → N₀.mem y (t 3))
    (by int16410)
  refine ⟨J,?_⟩
  intro a
  rw [z]
  constructor
  · rintro ⟨r,c⟩
    obtain ⟨p,m,rfl⟩ := (e.members _ _).mp r
    exact ⟨p,⟨(k _ m).mpr (fun u l => (see v _).mp
      (c _ _ ((e.graph _ _ _).mpr l) ((e.graph _ _ _).mpr (h m l)))),m⟩,rfl⟩
  rintro ⟨p,⟨y,m⟩,rfl⟩
  refine ⟨(e.mem _ _).mpr m,?_⟩
  intro x t l q
  obtain ⟨r,u,a,g,rfl⟩ := Large.Emb.Eval.old_edge e (show N₀.atPair (e.j p) (e.j V.empty) x from l)
  obtain rfl := e.inj _ _ g
  obtain ⟨w,v',b',i',rfl⟩ := Large.Emb.Eval.old_edge e (show N₀.atPair (e.j b) (e.j u) t from q)
  have eql := e.inj _ _ i'
  subst w
  have eq := (map_at d.map b').symm.trans (map_at d.map (h m a))
  exact (see v _).mpr (eq.symm ▸ (k _ m).mp y u a)

end IU13B1.Prior
