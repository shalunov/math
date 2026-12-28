import RelayObserveTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem accepts_image (e : Inclusion V E) :
    accepts E (e.j F) (e.j p) ↔ accepts V F p := by
  constructor
  · intro h x v k
    obtain ⟨y,t,b⟩ := h _ _ ((e.graph _ _ _).mpr k)
    obtain ⟨y',k',rfl⟩ := (read_image e).mp t
    obtain ⟨y'',b',eq⟩ := (observed_image e).mp b
    exact ⟨y',k',(e.inj _ _ eq) ▸ b'⟩
  intro h x v k
  obtain ⟨i,n,l,rfl,rfl⟩ := old_entries e k
  obtain ⟨w,m,t⟩ := h _ _ l
  exact ⟨_,(read_image e).mpr ⟨_,m,rfl⟩,(observed_image e).mpr ⟨_,t,rfl⟩⟩

theorem accepts_larger (c : Cut V F a H) (o : V.Ordinal a) (s : early V p a)
    (h : accepts V H p) : accepts V F p := by
  intro x v k
  have r : agreesTo V F H x := fun _ w =>
    ((c _).trans (and_iff_left (fun _ q => o.1 _ (s _ ⟨v,k⟩) _ (w _ q)))).symm
  obtain ⟨y,m,u,z,t,d,l⟩ := h _ _ k
  exact ⟨y,r.read.mpr m,u,z,((c _).mp t).1,d,r.read.mpr l⟩

theorem accepts_initial (sys : System V P L T D₀ φ ψ)
    (g : Generic (internalOrder sys.iter.orderOn) G) (c : Cut V P i R) (o : V.Ordinal i)
    (b : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G R))
    (k : Visible e G₀ (segment V G R)) (m : V.mem p R) : accepts E G₀ (e.j p) ↔ p ∈ G := by
  refine ⟨?_,fun h => accepts_in ((visible_read _ k _).mpr ⟨h,m⟩)⟩
  intro x
  let N := Cross.graph (cut_order sys.iter.orderOn c)
  let M := Cross.graph sys.iter.orderOn
  let l := checkInclusion M g
  have v : Visible l (filterObj M g) G := filter_mem _ _
  obtain ⟨H,u⟩ := visible_segment v R
  obtain ⟨j,_,a,w⟩ := embed_extension N b k
  obtain ⟨t,_,f,z⟩ := embed_extension N b u
  have h : accepts (extension N b) (filterObj N b) ((checkInclusion N b).j p) :=
    (accepts_image j).mp (by rw [a,w]; exact x)
  have y := (accepts_image t).mpr h
  rw [f,z] at y
  exact (accepts_iff sys g v ((c _).mp m).1).mp
    (accepts_larger (visible_cut l v u (fun _ i => g.valid _ i) c) (ordinal_up l o)
      ((early_image l).mpr ((c _).mp m).2) y)

end IU13B2.Dyadic.InternalTree.Loom
