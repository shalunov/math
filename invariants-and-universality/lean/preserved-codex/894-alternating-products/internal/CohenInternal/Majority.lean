import CohenInternal.Compact
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

/-- Strict relative half-mass of an open event, witnessed by a clopen
subevent of the given cylinder. All sizes use native model cardinalities. -/
def Majority (u : N M) (P : Real M → Prop) :=
  ∃ (d : N M) (Q : Real M → Prop), Region M Q ∧ Local d Q ∧
    (∀ r, Q r → InCyl r u ∧ P r) ∧ pow d < stretch (size Q d) (S (lo u))

theorem Majority.mono (h : Majority i P₁) (g : ∀ r, P₁ r → Q₁ r) : Majority i Q₁ := by
  obtain ⟨d,Q,q,l,b,t⟩ := h
  exact ⟨d,Q,q,l,fun r v => ⟨(b _ v).1,g r (b _ v).2⟩,t⟩

theorem acceptedL_iff (p : Op M) (i u : N M) (B : Real M) :
    AcceptedL p i u (graph B) ↔ Majority u (fun r => Hits p (graph (join B r)) i) := by
  constructor
  · rintro ⟨v,l,h,c⟩
    rw [layer_count p i u _ B l] at c
    refine ⟨lo v,_,layerR p i u _ B,layerL p i u _ B l,?_,tll h (stretch_mono _ c)⟩
    rintro r ⟨a,b⟩
    obtain ⟨t,z⟩ := (detect_iff _ _ _ _).mp b
    exact ⟨a,(cert_spec _ _ _ _).mpr ⟨t,_,z,own _ _⟩⟩
  rintro ⟨m,Q,d,l,h,g⟩
  obtain ⟨k,t⟩ := detect_bound d l (p:=p) (i:=i) (B:=B) (fun r v => (h r v).2)
  let n := plus m (plus k (lo u))
  have a : lo u ≤ n := ll (leQ _ _) (leQ _ _)
  have b : k ≤ n := ll (leP _ _) (leQ _ _)
  have c : size Q n ≤ size (Layer p i u n B) n := size_mono d (layerR _ _ _ _ _) _
    (fun r v => ⟨(h r v).1,t r v n b⟩)
  have y : pow n < stretch (size Q n) (S (lo u)) := by
    unfold n pow
    rw [size_scale d l,stretch_assoc,stretch_swap _ (plus k (lo u))]
    exact stretch_lt _ g
  refine ⟨cp n (size Q n),?_⟩
  simp only [lo_cp,hi_cp,layer_count p i u n B a]
  exact ⟨a,y,c⟩

open Representation (indexed indexedD compile_op)
def OpenCode (e i : N M) (B : Real M) := bit (run (indexed e) (graph B)) i = 1

theorem code_iff (e i : N M) (B : Real M) :
    OpenCode e i B ↔ Hits (universalOp M) (graph B) (cp e i) :=
  (run_spec _ _ _).trans (universalOp_iff _ _ _).symm

def Gate (W : Real M) (i a c : N M) :=
  ∀ q (B : Real M), OpenCode a q B ↔
    (bit W i = 1 → AcceptedL (universalOp M) (cp c q) (look (hi q) i) (graph B)) ∧
    (bit W i ≠ 1 → AcceptedC (universalOp M) (cp c q) (look (hi q) i) (graph B))

theorem gate_exists (W : Real M) (i c : N M) : ∃ a, Gate W i a c := by
  by_cases b : bit W i = 1
  · obtain ⟨p,h⟩ := realize (projectL (universalOp M) ((kon c).pair ident) (ident.right.look (kon i)))
    obtain ⟨e,f⟩ := compile_op p
    refine ⟨e,fun q B => ?_⟩
    simp only [OpenCode,f,h,b]
    simp
  obtain ⟨p,h⟩ := realize (projectC (universalOp M) ((kon c).pair ident) (ident.right.look (kon i)))
  obtain ⟨e,f⟩ := compile_op p
  refine ⟨e,fun q B => ?_⟩
  simp only [OpenCode,f,h]
  simp [b]

theorem Gate.category (v : Gate W i j k) (u : bit W i ≠ 1) (q : N M) (B : Real M) :
    OpenCode j q B ↔ ∃ r, InCyl r (look (hi q) i) ∧ OpenCode k q (join B r) := by
  simp only [v q B,acceptedC_iff,← code_iff]
  simp [u]

theorem Gate.measure (v : Gate W i j k) (u : bit W i = 1) (q : N M) (B : Real M) :
    OpenCode j q B ↔ Majority (look (hi q) i) (fun r => OpenCode k q (join B r)) := by
  simp only [v q B,acceptedL_iff,← code_iff]
  simp [u]

end CohenWords.Internal
