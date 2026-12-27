import IU222BandTail
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}

abbrev Stream (M : Model.{u}) := N M → Fn M

def StreamD (M : Model.{u}) (U : Stream M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {z j : Γ → N M},
    Num A z → Num A j → Num A (fun a => U (z a) (j a))

variable {U V W : Stream M}

def traceCost (U V : Stream M) (z j : N M) (_ : Real M) :=
  square (gap (U z j) (V z j))

def Dist (U V : Stream M) (z l : N M) := tally (traceCost U V z) l (tag 0)

def Close (U V : Stream M) :=
  ∃ a, ∀ l, ∃ m, ∀ z, m ≤ z → Dist U V z l ≤ weighted a (square z)

theorem traceCostD (u : StreamD M U) (v : StreamD M V) (z : N M) :
    Indices M (traceCost U V z) := by
  intro Γ A j r h _
  let g := gapD (u (Num.const z) h) (v (Num.const z) h)
  exact weightedD g g

theorem symmetric_gap (i j : N M) : gap i j = gap j i := by
  by_cases g : i ≤ j
  · by_cases t : j ≤ i
    · rw [anti g t]
    rw [gap,ite_eq_left g,gap,ite_eq_right t]
  have v := (total i j).resolve_left g
  rw [gap,ite_eq_right g,gap,ite_eq_left (.inr v)]

theorem Close.swap (h : Close U V) : Close V U := by
  have q : traceCost V U = traceCost U V :=
    funext fun z => funext fun j => funext fun _ => congrArg square (symmetric_gap _ _)
  simpa only [Close,Dist,q] using h

theorem close_join (u : StreamD M U) (v : StreamD M V) (w : StreamD M W)
    (h : Close U W) (g : Close V W) : Close U V := by
  obtain ⟨a,f⟩ := h
  obtain ⟨c,t⟩ := g
  refine ⟨twice (plus a c),fun l => ?_⟩
  obtain ⟨m,s⟩ := f l
  obtain ⟨n,p⟩ := t l
  refine ⟨plus m n,fun z e => ?_⟩
  apply ll (sum_triangle (traceCostD u v z) (traceCostD u w z) (traceCostD v w z)
    (tag 0) (fun _ => squared_triangle _ _ _) l)
  rw [twice_mul,wt_left_add]
  exact twice_le (sum_mono (s z (ll (leP _ _) e)) (p z (ll (leQ _ _) e)))

theorem close_iff (u : StreamD M U) (v : StreamD M V) (w : StreamD M W)
    (h : Close U V) : Close U W ↔ Close V W :=
  ⟨fun x => close_join v w u h.swap x.swap,fun x => close_join u w v h x.swap⟩

end Directions
end IU222FO.Decode
